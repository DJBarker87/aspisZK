#!/usr/bin/env python3
"""Prepare and run a unified reconstruction from a plain file tree."""
import argparse
import csv
import hashlib
import pathlib
import sys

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

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tree', required=True, type=pathlib.Path)
    parser.add_argument('--preflight-only', action='store_true')
    args = parser.parse_args()
    preflight(args.tree.resolve())
    if not args.preflight_only:
        parser.error('tree build is not yet configured; use --preflight-only')

if __name__ == '__main__':
    main()
