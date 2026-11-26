#!/usr/bin/env python3
"""Prepare and run a unified reconstruction from a plain file tree."""
import argparse
import csv
import hashlib
import pathlib
import sys
import os
import re
import shutil
import subprocess
import time

EVIDENCE = pathlib.Path('evidence/unify-20261125')
MANIFESTS = ('MANIFEST-66.tsv', 'MANIFEST-cert-prereqs-66.tsv', 'MANIFEST-cert-66.tsv')

def table(path):
    with path.open(newline='', encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def within(root, relative):
    path = (root / relative).resolve()
    if not path.is_relative_to(root):
        raise ValueError('path escapes tree: ' + relative)
    return path

def preflight(root):
    rows = []
    problems = []
    counts = [0, 0, 0]
    seen = set()
    for name in MANIFESTS:
        for row in table(root / EVIDENCE / name):
            module = row['module']
            if module in seen:
                raise ValueError('duplicate manifest module: ' + module)
            seen.add(module)
            tip = row['source_path']
            path = within(root, tip)
            found = hashlib.sha256(path.read_bytes()).hexdigest() if path and path.is_file() else 'missing'
            if found == row['sha256']:
                counts[0] += 1
            else:
                counts[1 if found == 'missing' else 2] += 1
                problems.append((module, tip or '(no selection)', row['sha256'], found))
            rows.append((row, path))
    print('found / missing / different: %d / %d / %d' % tuple(counts))
    if problems:
        out = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
        out.writerow(('module', 'tip_path', 'expected', 'found'))
        out.writerows(problems)
        raise SystemExit(1)
    return rows

PACKAGES = ('Cli', 'batteries', 'Qq', 'aesop', 'proofwidgets',
            'importGraph', 'LeanSearchClient', 'plausible', 'mathlib')

def library_paths(root, base, direct, packages, output):
    base, direct, packages, output = (p.resolve() for p in (base, direct, packages, output))
    if not base.is_dir() or not direct.is_dir() or not packages.is_dir():
        raise ValueError('BASE_ROOT, AENEAS_DIRECT and PACKAGES_ROOT must exist')
    index = root / 'artefact/build/base/BASE-EFFECTIVE-OBJECTS.sha256'
    indexed = index.read_text().splitlines() if index.exists() else None
    active = [p for p in PACKAGES if indexed is None or any(line.split(None, 1)[1].startswith('.lake/packages/' + p + '/') for line in indexed)]
    paths = [direct] + [packages / p / '.lake/build/lib/lean' for p in active] + [output]
    for path in paths:
        real = path.resolve()
        if not (real == direct or real == output or real.is_relative_to(packages)):
            raise ValueError('search path escapes permitted roots: ' + str(path))
        if path != output and not path.is_dir():
            raise ValueError('missing library directory: ' + str(path))
    print('effective LEAN_PATH: ' + os.pathsep.join(map(str, paths)), flush=True)
    # LIBRARY.tsv's Aeneas object hashes remain binding; when the base recipe
    # index is present, check its complete effective object set as well.
    expected = {}
    for row in table(root / EVIDENCE / 'LIBRARY.tsv'):
        if row['kind'] == 'object' and row['path'].startswith('x20/aeneas-objs/'):
            expected[direct / row['path'].removeprefix('x20/aeneas-objs/')] = row['sha256']
    if indexed is not None:
        for line in indexed:
            digest, rel = line.split(None, 1)
            if rel.startswith('.lake/build/lib/lean/'):
                path = within(direct, rel.removeprefix('.lake/build/lib/lean/'))
            elif rel.startswith('.lake/packages/'):
                path = within(packages, rel.removeprefix('.lake/packages/'))
            else:
                raise ValueError('unexpected base object path: ' + rel)
            if path in expected and expected[path] != digest:
                raise ValueError('library hash disagreement: ' + rel)
            expected[path] = digest
    failures = []
    for path, digest in expected.items():
        actual = hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else 'missing'
        if actual != digest:
            failures.append((str(path), digest, actual))
    if failures:
        writer = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
        writer.writerow(('library_path', 'expected', 'found'))
        writer.writerows(failures)
        raise ValueError('library hash check failed')
    print('library objects checked:', len(expected), flush=True)
    return paths

def build_tree(root, rows, paths, output, admission, revision, toolchain_root):
    evidence = root / EVIDENCE
    if output.exists() and (not output.is_dir() or any(p.name not in ('launcher.sh', 'tree_launch.sh', 'tree_runner.py') or not p.is_file() for p in output.iterdir())):
        raise ValueError('output must be empty or contain only launcher.sh and tree_runner.py')
    if output.is_relative_to(root) or root.is_relative_to(output):
        raise ValueError('output and input tree must be separate')
    by = {row['module']: (row, path) for row, path in rows}
    order = [r['module'] for n in ('ORDER.tsv', 'ORDER-cert.tsv') for r in table(evidence / n)]
    if len(order) != len(by) or set(order) != set(by):
        raise ValueError('orders do not contain each manifest module exactly once')
    position = {m: i for i, m in enumerate(order)}
    for module in order:
        for dep in by[module][0]['imports'].split(','):
            if dep in position and position[dep] >= position[module]:
                raise ValueError('order violates dependency: ' + module + ' -> ' + dep)
    roots = table(evidence / 'ROOTS.tsv')
    if any(r['module'] not in by for r in roots):
        raise ValueError('root missing from manifests')
    expected = [r for n in ('HEADLINES-AFTER.tsv', 'HEADLINES-AFTER-cert.tsv') for r in table(evidence / n)]
    if len(expected) != 32 or any(r['status'] != 'measured' for r in expected):
        raise ValueError('expected 32 measured headlines')
    output.mkdir(parents=True, exist_ok=True)
    src = output / 'src'
    objects = output / 'objects'
    src.mkdir(); objects.mkdir()
    for module, (row, path) in by.items():
        dest = src.joinpath(*module.split('.')).with_suffix('.lean')
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(path, dest)
        if hashlib.sha256(dest.read_bytes()).hexdigest() != row['sha256']:
            raise ValueError('source changed during staging: ' + module)
    for name in ('UnifyHeadlineAudit', 'UnifyCertificateAudit'):
        shutil.copyfile(evidence / 'lean' / (name + '.lean'), src / (name + '.lean'))
    lean_path = os.pathsep.join(map(str, paths))
    env = dict(os.environ, LEAN_PATH=lean_path, ELAN_TOOLCHAIN='leanprover/lean4:v4.36.0-rc2')
    ledger = output / 'LEDGER-fresh.tsv'
    with ledger.open('x', newline='') as f:
        writer = csv.writer(f, delimiter='\t', lineterminator='\n')
        writer.writerow(('target', 'attempt', 'exit', 'wall_seconds', 'peak_rss_kib', 'swap', 'source_revision', 'source_sha256', 'memory_high_gib', 'memory_max_gib'))
    def compile_one(module, oneoff=False):
        if shutil.disk_usage(output).free < 64 * 1024**3:
            raise RuntimeError('paused: host free space below 64 GiB; nothing deleted')
        high, cap, mem = (7, 8, 7000) if oneoff else (5, 6, 5500)
        if module in cert_modules or module == 'UnifyCertificateAudit': mem = 5000
        rel = pathlib.Path(*module.split('.')).with_suffix('.lean')
        obj = objects.joinpath(*module.split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        label = module.replace('.', '_') + ('-oneoff' if oneoff else '')
        log = output / (label + '.output'); timing = output / (label + '.time')
        subprocess.run([str(admission)], env=dict(env, STREAMB_CAP_G=str(cap)), check=True)
        extra = {'AspisFormal.CircleFibreRoots':['-DmaxRecDepth=20000'], 'R0P.CircleSampler':['-DmaxHeartbeats=1000000']}.get(module, [])
        cmd = ['systemd-run','--user','--scope','--expand-environment=no','-p',f'MemoryHigh={high}G','-p',f'MemoryMax={cap}G','-p','MemorySwapMax=0', '/usr/bin/time','-f','%e\t%M\t%W','-o',str(timing),'timeout','-k','5s','600s',str(toolchain_root / 'bin/lean'),f'--root={src}','-j1',f'-M{mem}','-DElab.async=false',*extra,'-o',str(obj),str(src / rel)]
        with log.open('x') as out:
            result = subprocess.run(cmd, env=env, stdout=out, stderr=subprocess.STDOUT)
        stats = timing.read_text().strip().splitlines()[-1].split('\t') if timing.exists() and timing.stat().st_size else ['unknown']*3
        if len(stats) != 3: stats = ['unknown']*3
        with ledger.open('a', newline='') as f:
            csv.writer(f, delimiter='\t', lineterminator='\n').writerow((module, label, result.returncode, *stats, revision, hashlib.sha256((src/rel).read_bytes()).hexdigest(), high, cap))
        return result.returncode, log
    cert_modules = {r['module'] for r in table(evidence / 'MANIFEST-cert-66.tsv')}
    state = {}
    for module in order:
        if any(dep in by and state.get(dep) != 'compiled' for dep in by[module][0]['imports'].split(',')):
            state[module] = 'blocked'; continue
        rc, log = compile_one(module)
        if rc and module == 'BinHonestStartFrames' and any(x in log.read_text(errors='replace').lower() for x in ('memory','killed','oom')):
            rc, log = compile_one(module, True)
        state[module] = 'compiled' if rc == 0 else 'failed'
    if any(state[r['module']] != 'compiled' for r in roots):
        raise RuntimeError('root compilation incomplete: ' + str({x: list(state.values()).count(x) for x in ('compiled','failed','blocked')}))
    outputs = {}
    for name in ('UnifyHeadlineAudit', 'UnifyCertificateAudit'):
        rc, log = compile_one(name)
        if rc: raise RuntimeError('audit failed: ' + name)
        outputs[name] = log.read_text(errors='replace')
    diff = []
    for row in expected:
        n = row['headline']; audit = 'UnifyCertificateAudit' if row['environment'] == 'certificate' else 'UnifyHeadlineAudit'
        text = outputs[audit]
        matches = list(re.finditer(r"(?m)^'" + re.escape(n) + r"'\s+depends on axioms:\s*(\[[^\]]*\])", text))
        if len(matches) != 1: raise ValueError('missing or repeated axiom output: ' + n)
        match = matches[0]
        starts = list(re.finditer(r'(?m)^' + re.escape(n) + r'(?=\s|:|\.\{)', text[:match.start()]))
        if not starts: raise ValueError('missing check output: ' + n)
        check = text[starts[-1].start():match.start()].strip()
        names = lambda x: [v.strip() for v in x.strip('[]').split(',') if v.strip()]
        same_check = ' '.join(check.split()) == ' '.join(row['check_output'].split())
        same_axioms = names(match[1]) == names(row['axioms'])
        diff.append((n, str(same_check).lower(), str(same_axioms).lower(), row['check_output'], check, row['axioms'], match[1]))
    with (output / 'HEADLINE-DIFF-fresh.tsv').open('x', newline='') as f:
        writer = csv.writer(f, delimiter='\t', lineterminator='\n'); writer.writerow(('headline','check_matches','axioms_match','expected_check','found_check','expected_axioms','found_axioms')); writer.writerows(diff)
    if any(r[1:3] != ('true','true') for r in diff):
        raise RuntimeError('headline differences found; see HEADLINE-DIFF-fresh.tsv')
    print('headline audits matched:', len(diff))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tree', required=True, type=pathlib.Path)
    parser.add_argument('--preflight-only', action='store_true')
    parser.add_argument('--base-root', type=pathlib.Path)
    parser.add_argument('--aeneas-direct', type=pathlib.Path)
    parser.add_argument('--packages-root', type=pathlib.Path)
    parser.add_argument('--output', type=pathlib.Path)
    parser.add_argument('--admission', type=pathlib.Path)
    parser.add_argument('--revision', default='plain-tree')
    parser.add_argument('--toolchain-root', type=pathlib.Path)
    args = parser.parse_args()
    rows = preflight(args.tree.resolve())
    if not args.preflight_only:
        if not all((args.base_root, args.aeneas_direct, args.packages_root, args.output, args.toolchain_root)):
            parser.error('build requires --base-root, --aeneas-direct, --packages-root, --output and --toolchain-root')
        if not args.admission or not args.admission.is_file():
            parser.error('build requires --admission pointing to turn.sh')
        if not (args.toolchain_root / 'bin/lean').is_file():
            parser.error('toolchain-root must contain bin/lean')
        paths = library_paths(args.tree.resolve(), args.base_root, args.aeneas_direct, args.packages_root, args.output.resolve() / 'objects')
        build_tree(args.tree.resolve(), rows, paths, args.output.resolve(), args.admission.resolve(), args.revision, args.toolchain_root.resolve())

if __name__ == '__main__':
    main()
