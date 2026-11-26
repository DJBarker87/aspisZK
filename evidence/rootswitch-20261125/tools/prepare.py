#!/usr/bin/env python3
"""Reconstruct the proposed sources from committed selection bytes and patches.

Shared sources are written only to an external staging directory. Nothing in
the selected shared tree is edited. --initialize installs the four explicitly
selected privacy sources from the authorized first-pass commit.
"""
import argparse, csv, difflib, hashlib, json, pathlib, subprocess, tempfile

E = pathlib.Path('evidence/rootswitch-20261125')
U = pathlib.Path('evidence/unify-20261125')
BASE = '33bf94e4a8c'
FIRST = '55cb79f7f51'
ROOTS = {'BinGrammar', 'BinMerkle32Path', 'BinMerkleNodeCodec',
         'AspisRRObligationConcreteGrammar', 'AspisRR84SourceWidths'}
PRIVACY = ['ComposeWidths35P', 'ComposeSeparation34P', 'HonestPreludeJoin',
           'AspisPrivacyCertificate56aP']

def git(*args):
    return subprocess.check_output(['git', *args])

def blobs(revision, paths):
    paths = list(dict.fromkeys(paths))
    data = subprocess.check_output(['git', 'cat-file', '--batch'],
           input=''.join(revision+':'+p+'\n' for p in paths).encode())
    result = {}; offset = 0
    for path in paths:
        j = data.index(b'\n', offset)
        fields = data[offset:j].split(); assert fields[1] == b'blob', path
        size = int(fields[2]); offset = j+1
        result[path] = data[offset:offset+size]; offset += size+1
    return result

def table(p):
    return list(csv.DictReader(p.open(), delimiter='\t'))

def write(p, rows, fields):
    with p.open('w') as f:
        w = csv.DictWriter(f, fields, delimiter='\t', lineterminator='\n')
        w.writeheader(); w.writerows(rows)

def sha(b): return hashlib.sha256(b).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--initialize', action='store_true')
    p.add_argument('--stage', type=pathlib.Path)
    p.add_argument('--revision', default='HEAD')
    a = p.parse_args()
    sel = {}
    for r in table(pathlib.Path('artefact/selection/SELECTION.tsv')):
        sel.setdefault(r['module'], []).append(r)
    groups = [table(U / n) for n in ('MANIFEST.tsv', 'MANIFEST-cert-prereqs.tsv', 'MANIFEST-cert.tsv')]
    by = {r['module']: dict(r, layer=layer) for layer, rs in enumerate(groups) for r in rs}
    assert len(by) == sum(map(len, groups)) == 3573
    order = [r['module'] for name in ('ORDER.tsv', 'ORDER-cert.tsv') for r in table(U / name)]
    assert len(order) == len(by) and set(order) == set(by)
    cone = set(ROOTS)
    while True:
        nxt = cone | {m for m, r in by.items() if set(r['imports'].split(',')) & cone}
        if nxt == cone: break
        cone = nxt
    lead = {r['module'] for r in table(E / 'LEAD-CONE.tsv')}
    first = cone & {r['module'] for r in groups[0]}
    paths = {}
    for m, r in by.items():
        matches = [s for s in sel.get(m, []) if s['sha256'] == r['sha256']]
        if not matches and len(sel.get(m, [])) == 1: matches = sel[m]
        assert len({x['tip_path'] for x in matches}) == 1, m
        paths[m] = matches[0]['tip_path']
    baseline = blobs(BASE, paths.values())
    current = baseline if a.initialize else blobs(a.revision, paths.values())
    for m, r in by.items():
        b = baseline[paths[m]]
        assert sha(b) == r['sha256'], (m, 'baseline SHA mismatch')
    if a.initialize:
        restated = []
        # Full definition bodies are included for layout constants/functions.
        spans = {
          'ComposeWidths35P': [('length35', 'def length35 ', '\ntheorem ')],
          'ComposeSeparation34P': [('parent_length34', 'theorem parent_length34 ', ' := by')],
          'HonestPreludeJoin': [('binary_frame', 'theorem binary_frame ', ' := rfl')],
          'AspisPrivacyCertificate56aP': [
            ('parentWidth56', 'def parentWidth56 ', '\n'),
            ('parentRightOff56', 'def parentRightOff56 ', '\n')],
        }
        for m in PRIVACY:
            dest = pathlib.Path(paths[m]); old = git('show', BASE + ':' + paths[m]).decode()
            new = git('show', FIRST + ':' + paths[m]).decode()
            dest.write_text(new)
            for decl, start, end in spans[m]:
                def get(s):
                    i = s.index(start); j = s.index(end, i + len(start))
                    return s[i:j].strip()
                x, y = get(old), get(new)
                assert x != y
                restated.append(dict(module=m, declaration=decl, old=x, new=y,
                                     added_premises='none; node-layout change only'))
        write(E / 'RESTATED.tsv', restated, ['module', 'declaration', 'old', 'new', 'added_premises'])
        write(E / 'ADDED.tsv', [dict(module='ComposeWidths35P', declaration='parent_public_lengths35',
              added_premise='publicWidth_added : P % 4 = 0', disposition='new auxiliary lemma; headline premise unchanged')],
              ['module', 'declaration', 'added_premise', 'disposition'])
        write(E / 'UNSELECTED.tsv', [dict(module=m, disposition='absent from selection and all three manifests; not staged; LEAD TO CONFIRM')
              for m in ['ComposeWidths35', 'ComposeSeparation34', 'AspisPrivacyCertificate56a']], ['module', 'disposition'])
    # Apply the canonical root diff in a temporary tree, then map to tip paths.
    with tempfile.TemporaryDirectory(prefix='rootswitch-root-patch-') as tmp:
        tmp = pathlib.Path(tmp)
        root_patch = (E / 'patches/A-ROOT-DIFF.patch').read_text()
        canon = [line[6:] for line in root_patch.splitlines() if line.startswith('+++ b/')]
        for path in canon:
            dest = tmp / path; dest.parent.mkdir(parents=True, exist_ok=True)
            # These canonical paths exist on the base even when tip_path is ported.
            dest.write_bytes(git('show', BASE + ':' + path))
        subprocess.run(['patch', '-p1', '--batch', '-i', str((E / 'patches/A-ROOT-DIFF.patch').resolve())],
                       cwd=tmp, check=True, stdout=subprocess.DEVNULL)
        roots = {pathlib.Path(path).stem: (tmp / path).read_bytes() for path in canon}
    stage = a.stage.resolve() if a.stage else None
    if stage:
        assert not stage.exists(), 'stage must be new'
        assert not stage.is_relative_to(pathlib.Path.cwd().resolve()), 'shared overlay must be outside repository'
        (stage / 'src').mkdir(parents=True)
    manifest = []
    for m in order:
        r = by[m]; b = current[paths[m]] if not a.initialize else pathlib.Path(paths[m]).read_bytes()
        if m in roots: b = roots[m]
        patch = E / 'patches' / (m + '.patch')
        if patch.exists():
            with tempfile.TemporaryDirectory(prefix='rootswitch-patch-') as tmp:
                src = pathlib.Path(tmp) / (m + '.lean'); src.write_bytes(b)
                subprocess.run(['patch', '--batch', str(src), str(patch.resolve())], check=True,
                               stdout=subprocess.DEVNULL)
                b = src.read_bytes()
        row = dict(module=m, rule=r['rule'], tip_path=paths[m], sha256=sha(b),
                   baseline_sha256=r['sha256'], imports=r['imports'], layer=r['layer'],
                   cone=int(m in cone), origin=(FIRST if m in PRIVACY or m in roots else BASE))
        manifest.append(row)
        if stage:
            dest = stage / 'src' / pathlib.Path(*m.split('.')).with_suffix('.lean')
            dest.parent.mkdir(parents=True, exist_ok=True); dest.write_bytes(b)
    write(E / 'MANIFEST.tsv', manifest, list(manifest[0]))
    write(E / 'ORDER.tsv', [dict(sequence=i+1, module=m) for i, m in enumerate(order) if m in cone], ['sequence','module'])
    metadata = dict(base=BASE, first_pass=FIRST, modules=len(by), cone=len(cone),
                    first_walk=len(first), certificate=sum(r['layer']==2 and r['module'] in cone for r in by.values()),
                    prerequisites=sum(r['layer']==1 and r['module'] in cone for r in by.values()),
                    extra_vs_lead=sorted(first-lead), missing_vs_lead=sorted(lead-first),
                    privacy_edits=PRIVACY, shared_root_modules=sorted(roots))
    (E / 'PREFLIGHT.json').write_text(json.dumps(metadata, indent=2) + '\n')
    # Per-root audits allow independent headlines after an import blocker.
    headlines = [r for n in ('HEADLINES-AFTER.tsv','HEADLINES-AFTER-cert.tsv') for r in table(U/n)]
    write(E / 'HEADLINES-BEFORE.tsv', headlines, list(dict.fromkeys(k for r in headlines for k in r)))
    for m in dict.fromkeys(r.get('audit_root', '') or r['module'] for r in headlines):
        rows = [r for r in headlines if (r.get('audit_root','') or r['module']) == m]
        src = 'import ' + m + '\nimport Lean\n'
        for r in rows: src += '#check '+r['headline']+'\n#print axioms '+r['headline']+'\n'
        (E / 'lean' / ('RootsAudit_' + m + '.lean')).write_text(src)
    if stage:
        for src in (E/'lean').glob('*.lean'):
            (stage/'src'/src.name).write_bytes(src.read_bytes())
    print(json.dumps(metadata))

if __name__ == '__main__': main()
