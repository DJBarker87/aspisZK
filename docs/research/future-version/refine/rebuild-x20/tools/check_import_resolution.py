#!/usr/bin/env python3
"""Read-only committed-source/import and recorded LEAN_PATH audit.

Run with python3 -I. Reads Git blobs, never the source worktree or .olean trees.
Std/Lean/Mathlib witnesses can be collected read-only (--host), or supplied from
that retained JSON output (--package-witnesses) for an offline repeat. Emits JSON
to stdout only. Exit 1 means unresolved imports; overlay flags are a separate gate.
This is source-name resolution, not elaboration, an axiom audit, or build approval.
"""
import argparse
import collections
import hashlib
import json
import re
import shlex
import subprocess
import sys
import urllib.request

REFINE = 'docs/research/future-version/lean/refine/'
RECORD = 'docs/research/future-version/refine/'
EVIDENCE = 'evidence/aspis-extraction-20261112/'
W = '/home/dombarker/project-offloads/future-version-20261111'
LEAN_REV = 'b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a'
MATHLIB_REV = '9d581dfff2e41de989072ea63abf3daf69311520'


def git(*args):
    return subprocess.check_output(['git', *args])


class Tree:
    def __init__(self, revision):
        self.revision = git('rev-parse', revision).decode().strip()
        self.paths = {}
        for row in git('ls-tree', '-rz', self.revision).split(b'\0'):
            if row:
                info, path = row.split(b'\t', 1)
                mode, kind, oid = info.decode().split()
                if kind == 'blob':
                    self.paths[path.decode()] = oid
        self.cache = {}
        self.proc = subprocess.Popen(['git', 'cat-file', '--batch'],
                                     stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def read(self, path):
        oid = self.paths[path]
        if oid not in self.cache:
            self.proc.stdin.write((oid + '\n').encode())
            self.proc.stdin.flush()
            size = int(self.proc.stdout.readline().split()[2])
            self.cache[oid] = self.proc.stdout.read(size)
            assert self.proc.stdout.read(1) == b'\n'
        return self.cache[oid]

    def close(self):
        self.proc.stdin.close()
        assert self.proc.wait() == 0


def sha(data):
    return hashlib.sha256(data).hexdigest()


def clean(text):
    """Remove nested comments and strings, preserving newlines and token spacing."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            out.append('  ')
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            out.append('  ')
            i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text.startswith('--', i):
            j = text.find('\n', i)
            j = len(text) if j < 0 else j
            out.append(' ' * (j - i))
            i = j
        elif text[i] == '"':
            out.append(' ')
            i += 1
            while i < len(text):
                c = text[i]
                out.append('\n' if c == '\n' else ' ')
                i += 1
                if c == '\\' and i < len(text):
                    out.append(' ')
                    i += 1
                elif c == '"':
                    break
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'unterminated comment'
    return ''.join(out)


def imports(data):
    # Lean's import header permits whitespace/newlines between module names.
    # Reserved command words terminate the header; quoted identifiers survive.
    txt = clean(data.decode())
    tokens = re.findall(r'«[^»]+»|[^\s]+', txt)
    reserved = set("import prelude module public private meta all open namespace section end set_option variable variables universe universes noncomputable def theorem lemma abbrev opaque axiom axioms constant constants instance example inductive structure class attribute initialize builtin_initialize export notation infix infixl infixr prefix postfix macro syntax elab deriving declare_syntax_cat mutual unsafe protected partial local scoped".split())
    result, i = [], 0
    while i < len(tokens):
        token = tokens[i]
        if token in {'public', 'private', 'meta', 'prelude', 'module'}:
            i += 1
        elif token == 'import':
            i += 1
            if i < len(tokens) and tokens[i] == 'all':
                i += 1
            start = i
            while i < len(tokens) and tokens[i] not in reserved:
                name = tokens[i]
                if not re.fullmatch(r'[\w.\u00ab\u00bb]+', name):
                    break
                result.append(name)
                i += 1
            assert i > start, 'empty/unrecognized import'
        else:
            break
    return list(dict.fromkeys(result))


def module(path, root):
    return path[len(root):-5].replace('/', '.')


def package_witnesses(names, host):
    """Read host package inputs; verify against exact committed upstream bytes."""
    request = sorted(names)
    remote = '''import base64,hashlib,json,pathlib,subprocess
W = %r
names = %r
rows = {}
math = pathlib.Path(W+'/x3/aeneas-src/backends/lean/.lake/packages/mathlib')
lean = pathlib.Path('/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/src/lean')
for name in names:
    rel = name.replace('.', '/')+'.lean'
    if name.startswith('Mathlib.'):
        rev = subprocess.check_output(['git','-C',str(math),'rev-parse','HEAD']).decode().strip()
        data = subprocess.check_output(['git','-C',str(math),'show',rev+':'+rel])
        current = (math/rel).read_bytes()
        rows[name] = dict(repository='leanprover-community/mathlib4', revision=rev,
            path=rel, sha256=hashlib.sha256(data).hexdigest(),
            git_blob=subprocess.check_output(['git','-C',str(math),'rev-parse',rev+':'+rel]).decode().strip(),
            host_path=str(math/rel), host_sha256=hashlib.sha256(current).hexdigest())
    else:
        data = (lean/rel).read_bytes()
        rows[name] = dict(repository='leanprover/lean4', revision=%r,
            path='src/'+rel, host_path=str(lean/rel), host_sha256=hashlib.sha256(data).hexdigest())
print(json.dumps(rows))
''' % (W, request, LEAN_REV)
    output = subprocess.check_output(['ssh', '-o', 'BatchMode=yes', host,
                                      'python3 -I -c ' + shlex.quote(remote)])
    rows = json.loads(output)
    for name, row in rows.items():
        expected = MATHLIB_REV if name.startswith('Mathlib.') else LEAN_REV
        assert row['revision'] == expected, (name, row['revision'])
        if row['repository'] == 'leanprover/lean4':
            url = 'https://raw.githubusercontent.com/' + row['repository'] + '/' + expected + '/' + row['path']
            with urllib.request.urlopen(url, timeout=30) as response:
                data = response.read()
            row['sha256'] = sha(data)
            row['git_blob'] = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
            row['url'] = url
        assert row['sha256'] == row['host_sha256'], name
    return rows


def strings(value):
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for child in value.values():
            yield from strings(child)
    elif isinstance(value, list):
        for child in value:
            yield from strings(child)


def walk_json(value, landed, pointer='', inherited_path=None):
    """Normalize structured, argv, shell, nested-receipt and lowercase formats."""
    if isinstance(value, dict):
        own_path = value.get('LEAN_PATH', value.get('lean_path', inherited_path))
        is_receipt = 'attempt' in value or ('module' in value and own_path)
        if is_receipt:
            name = value.get('module')
            source_fields = [value.get(k) for k in
                             ('source_file', 'target', 'source', 'argv', 'argv.txt',
                              'command', 'cmd', 'wrapper_command') if value.get(k)]
            if name not in landed:
                found = set()
                for text in strings(source_fields):
                    for token in re.findall(r"[\w./-]+\.lean(?:\.new)?", text):
                        for mod, path in landed.items():
                            suffix = mod.replace('.', '/') + '.lean'
                            if token.removesuffix('.new') == suffix or token.removesuffix('.new').endswith('/' + suffix):
                                found.add(mod)
                    if text in landed:
                        found.add(text)
                    elif text.replace('/', '.') in landed:
                        found.add(text.replace('/', '.'))
                if len(found) == 1:
                    name = found.pop()
            paths = [own_path] if isinstance(own_path, str) else []
            # A recorded expanded receipt is stronger than a shell expression.
            for text in strings(value):
                paths.extend(re.findall(r"LEAN_PATH=([^\s\"';`]+)", text))
                paths.extend(line.strip() for line in text.splitlines()
                             if line.strip().startswith(W + '/') and ':' in line
                             and ' ' not in line.strip() and '/.lean' not in line)
            paths = [p for p in paths if '/p0/' in p or p.startswith(W + '/')]
            paths.sort(key=lambda p: ('$' in p, -len(p)))
            if name in landed:
                row = dict(value)
                row['module'] = name
                row['LEAN_PATH'] = paths[0].replace('$W', W) if paths else None
                yield pointer, row
        for key, child in value.items():
            # A nested receipt belongs to this attempt; don't count it twice.
            if is_receipt and key == 'receipt':
                continue
            yield from walk_json(child, landed, pointer + '/' + str(key), own_path)
    elif isinstance(value, list):
        for i, child in enumerate(value):
            yield from walk_json(child, landed, pointer + '/' + str(i), inherited_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--landed', default='origin/future-version')
    parser.add_argument('--candidate', help='committed candidate revision, imports audited separately')
    parser.add_argument('--host', help='read-only SSH for standard package witnesses')
    parser.add_argument('--package-witnesses', help='retained JSON report for offline replay')
    args = parser.parse_args()
    tree = Tree(args.landed)
    candidates = Tree(args.candidate) if args.candidate else None
    selected = {}
    # Only explicit source roots are admissible; no basename guesses, historical
    # overlays, old-port inputs, scratch modules or arbitrary same-name sources.
    roots = [REFINE, REFINE + 'bind/', REFINE + 'r33-436/']
    landed = {}
    for path in sorted(tree.paths):
        if path.startswith(REFINE) and path.endswith('.lean'):
            root = next((r for r in roots[1:] if path.startswith(r)), REFINE)
            name = module(path, root)
            assert name not in landed, name
            landed[name] = path
    x6root = EVIDENCE + 'x6-ported-src/'
    for row in json.loads(tree.read(x6root + 'provenance/module-manifest.json')):
        path = x6root + row['path']
        assert sha(tree.read(path)) == row['sha256'], path
        selected[row['module']] = (path, 'committed-x6-object-set-source')
    for path in sorted(tree.paths):
        if path.startswith('docs/research/future-version/lean/') and not path.startswith(REFINE) and path.endswith('.lean'):
            selected.setdefault(module(path, 'docs/research/future-version/lean/'),
                                (path, 'committed-model-source'))
    # Retained byte-matched source-plan selections for the R33 objects, when not
    # supplied by the newer committed x6 evidence or current model/refine tree.
    plan = json.loads(tree.read(RECORD + 'rebuild-x20/source-plan.json'))
    for row in plan['modules']:
        if row['committed_path'] in tree.paths:
            assert sha(tree.read(row['committed_path'])) == row['source_sha256']
            selected.setdefault(row['module'], (row['committed_path'], 'committed-object-set-source-plan'))
    joint = EVIDENCE + 'x20-disc/host-record/joint-sources/'
    for path in tree.paths:
        if path.startswith(joint + ('Aspis')) and path.endswith('.lean'):
            selected[module(path, joint)] = (path, 'committed-packaged-program-source')
    selected['Aeneas'] = (EVIDENCE + 'x20-disc/host-record/unpatched-control/src/Aeneas.lean',
                          'committed-library-root-source')
    selected.update({name: (path, 'landed-refine') for name, path in landed.items()})
    files = []
    for name, path in sorted(landed.items()):
        data = tree.read(path)
        files.append(dict(module=name, path=path, git_blob=tree.paths[path],
                          sha256=sha(data), imports=imports(data)))
    needed = {dep for row in files for dep in row['imports']}
    standard = {name for name in needed if name == 'Std' or name.startswith(('Mathlib.', 'Lean.', 'Std.', 'Init.'))}
    if args.package_witnesses:
        import gzip
        opener = gzip.open if args.package_witnesses.endswith('.gz') else open
        with opener(args.package_witnesses, 'rt') as stream:
            packages = json.load(stream)['package_witnesses']
    elif args.host:
        packages = package_witnesses(standard, args.host)
    else:
        packages = {}
    resolutions, unresolved = {}, []
    for name in sorted(needed):
        if name in selected:
            path, kind = selected[name]
            resolutions[name] = dict(kind=kind, path=path, git_blob=tree.paths[path], sha256=sha(tree.read(path)))
        elif name in packages:
            row = packages[name]
            expected = MATHLIB_REV if name.startswith('Mathlib.') else LEAN_REV
            assert row['revision'] == expected and row['sha256'] == row['host_sha256'], name
            resolutions[name] = dict(kind='committed-upstream-package-source', **row)
        else:
            unresolved.append(dict(module=name, importers=[r['module'] for r in files if name in r['imports']]))
    candidate_files, candidate_unresolved = [], []
    if candidates:
        for path in sorted(candidates.paths):
            if path.startswith(REFINE) and path.endswith('.lean') and path not in tree.paths:
                data = candidates.read(path)
                candidate_files.append(dict(path=path, git_blob=candidates.paths[path], sha256=sha(data), imports=imports(data)))
        candidate_names = {module(r['path'], REFINE) for r in candidate_files}
        for row in files + candidate_files:
            for dep in row['imports']:
                if dep in selected and dep not in resolutions:
                    source_path, kind = selected[dep]
                    resolutions[dep] = dict(kind=kind, path=source_path, git_blob=tree.paths[source_path], sha256=sha(tree.read(source_path)))
                if dep not in resolutions and dep not in candidate_names:
                    candidate_unresolved.append(dict(importer=row.get('module', row['path']), module=dep))
    # All committed JSON receipts in refine/, not just successful X20 attempts.
    # Conservatively flag any lane root before a non-lane root: an output path
    # under p0 is not evidence of an overlay-free dependency closure.
    flags, audited_records, receipts_without_overlay, missing_path_receipts = [], [], [], []
    for path in sorted(tree.paths):
        if not path.startswith(RECORD) or not path.endswith(('.json', '.json.gz')):
            continue
        raw = tree.read(path)
        if path.endswith('.gz'):
            import gzip
            raw = gzip.decompress(raw)
        try:
            value = json.loads(raw)
        except (ValueError, UnicodeDecodeError):
            continue
        rows = list(walk_json(value, landed))
        if rows:
            audited_records.append(dict(path=path, sha256=sha(tree.read(path)), receipts=len(rows)))
        for pointer, row in rows:
            if row['module'] not in landed:
                continue
            lean_path = row['LEAN_PATH']
            if not isinstance(lean_path, str):
                missing_path_receipts.append(dict(module=row['module'], record=path, pointer=pointer, attempt=row.get('attempt')))
                continue
            entries = lean_path.strip().split(':')
            first_non_lane = next((i for i, p in enumerate(entries) if '/p0/' not in p), len(entries))
            overlay = [dict(index=i, path=p) for i, p in enumerate(entries) if re.search(r'/p0/[^/]+/', p)]
            receipt = dict(module=row['module'], record=path, pointer=pointer,
                           attempt=row.get('attempt'), exit=row.get('exit'),
                           source_sha256=row.get('source_sha256'), LEAN_PATH=lean_path)
            if overlay:
                flags.append(dict(**receipt, lane_overlay_entries=overlay,
                                  overlay_ahead_of_non_lane_build=any(x['index'] < first_non_lane for x in overlay),
                                  final_environment_accepted=False))
            else:
                receipts_without_overlay.append(receipt)
    historical = 'contracts.SdkTypeModels_poolAccountInfoClone'
    pool_use = 'AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone'
    graph = {row['module']: row['imports'] for row in files}
    affected = {'TrustedStd_rangeClone'}
    while True:
        new = affected | {m for m, ds in graph.items() if set(ds) & affected}
        if new == affected:
            break
        affected = new
    report = dict(schema=1, scope='Every explicit source import in every landed lean/refine file (including bind, contracts and r33-436); source-name resolution only, not a recursive compilation gate.',
                  landed_revision=tree.revision, candidate_revision=candidates.revision if candidates else None,
                  files=files, resolutions=resolutions, unresolved=unresolved,
                  candidate_files=candidate_files, candidate_unresolved=candidate_unresolved,
                  package_witnesses=packages, receipt_records=audited_records,
                  overlay_flags=flags, receipts_without_overlay=receipts_without_overlay,
                  recorded_receipts_without_lean_path=missing_path_receipts,
                  modules_without_recorded_lean_path_receipt=sorted(set(landed)-{r['module'] for r in flags+receipts_without_overlay}),
                  receipt_scope='All committed refine/**/*.json and .json.gz receipts, including nested receipt, argv, shell, LEAN_PATH and lean_path formats; unresolved/missing paths are explicit, never inferred clean.',
                  stale_overlay=dict(module=historical, disposition='STALE OVERLAY OBJECT, predating S2-ENTRY reclassification; no shim',
                                     landed_import_references=sum(r['imports'].count(historical) for r in files),
                                     landed_identifier_reference_files=[p for p in landed.values() if 'AspisContracts.SdkTypeModels.poolAccountInfoClone' in clean(tree.read(p).decode())],
                                     current_identifier=pool_use,
                                     current_identifier_reference_files=[p for p in landed.values() if pool_use in clean(tree.read(p).decode())]),
                  range_shim_affected_landed_modules=sorted(affected & set(landed)),
                  summary=dict(landed_files=len(files), import_edges=sum(len(r['imports']) for r in files),
                               unique_imports=len(needed), unresolved=len(unresolved),
                               candidate_unresolved=len(candidate_unresolved), overlay_flag_receipts=len(flags),
                               overlay_flag_modules=len({r['module'] for r in flags})),
                  final_environment_approved=False)
    tree.close()
    if candidates:
        candidates.close()
    json.dump(report, sys.stdout, indent=2, sort_keys=True)
    print()
    return int(bool(unresolved))


if __name__ == '__main__':
    sys.exit(main())
