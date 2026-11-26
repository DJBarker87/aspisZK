#!/usr/bin/env python3
"""Run remaining carry targets serially, stopping at checkpoint or first failure."""
import csv, pathlib, subprocess, sys
w = pathlib.Path.home() / 'project-offloads/epschk66-20261126'
receipts = w / 'receipts'
rows = list(csv.DictReader((w / 'evidence/epschk66-20261126/CARRY.tsv').open(), delimiter='\t'))
def success(name):
    for p in (receipts / name, receipts / (name + '-b2')):
        if (p / 'DONE').exists() and (p / 'exit').read_text().strip() == '0':
            return True
    return False
for row in rows:
    name = row['module']
    if success(name):
        continue
    if len(list(receipts.glob('*/DONE'))) >= 108:
        sys.exit(60)
    deps = set(row['imports'].split(',')) & {r['module'] for r in rows}
    if any(not success(dep) for dep in deps):
        sys.exit(95)
    run = name + '-b2'
    p = subprocess.run(['bash', str(w / 'evidence/epschk66-20261126/tools/target.sh'), name, '0e4d1bf3b6a', run])
    receipt = receipts / run
    if p.returncode or not (receipt / 'DONE').exists() or (receipt / 'exit').read_text().strip() != '0':
        sys.exit(1)
sys.exit(0)
