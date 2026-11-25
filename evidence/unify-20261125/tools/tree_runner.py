#!/usr/bin/env python3
"""Prepare and run a unified reconstruction from a plain file tree."""
import argparse
import csv
import hashlib
import pathlib
import sys
import os

EVIDENCE = pathlib.Path('evidence/unify-20261125')
MANIFESTS = ('MANIFEST.tsv', 'MANIFEST-cert-prereqs.tsv', 'MANIFEST-cert.tsv')

def table(path):
    with path.open(newline='', encoding='utf-8') as f:
        return list(csv.DictReader(f, delimiter='\t'))

def within(root, relative):
    path = (root / relative).resolve()
    if not path.is_relative_to(root):
        raise ValueError('path escapes tree: ' + relative)
    return path

def preflight(root):
    selection = table(root / 'artefact/selection/SELECTION.tsv')
    if not selection or list(selection[0])[6] != 'tip_path':
        raise ValueError('selection table must have tip_path in column seven')
    selected = {}
    for row in selection:
        if row['module'] in selected:
            raise ValueError('duplicate selection: ' + row['module'])
        selected[row['module']] = row['tip_path']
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
            tip = selected.get(module, '')
            path = within(root, tip) if tip else None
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
    paths = [direct] + [packages / p / '.lake/build/lib/lean' for p in PACKAGES] + [output]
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
    index = root / 'artefact/build/base/BASE-EFFECTIVE-OBJECTS.sha256'
    if index.exists():
        for line in index.read_text().splitlines():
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

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tree', required=True, type=pathlib.Path)
    parser.add_argument('--preflight-only', action='store_true')
    parser.add_argument('--base-root', type=pathlib.Path)
    parser.add_argument('--aeneas-direct', type=pathlib.Path)
    parser.add_argument('--packages-root', type=pathlib.Path)
    parser.add_argument('--output', type=pathlib.Path)
    args = parser.parse_args()
    preflight(args.tree.resolve())
    if not args.preflight_only:
        if not all((args.base_root, args.aeneas_direct, args.packages_root, args.output)):
            parser.error('build requires --base-root, --aeneas-direct, --packages-root and --output')
        library_paths(args.tree.resolve(), args.base_root, args.aeneas_direct, args.packages_root, args.output.resolve() / 'objects')
        parser.error('tree build is not yet configured; use --preflight-only')

if __name__ == '__main__':
    main()
