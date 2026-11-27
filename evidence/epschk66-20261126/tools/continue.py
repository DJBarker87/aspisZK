#!/usr/bin/env python3
"""Continue independent carry targets serially, stopping on the first failure."""
import csv, os, pathlib, subprocess, sys
w = pathlib.Path.home() / 'project-offloads/epschk66-20261126'
rows = list(csv.DictReader((w / 'evidence/epschk66-20261126/CARRY.tsv').open(), delimiter='\t'))
names = {r['module'] for r in rows} | {'ComposeFinalWu', 'AspisPrivacyCertificate63n'}
receipts = w / 'receipts'
for row in rows:
    name = row['module']
    if (receipts / name / 'DONE').exists():
        continue
    deps = set(row['imports'].split(',')) & names
    if any(not (receipts / d / 'DONE').exists() or (receipts / d / 'exit').read_text().strip() != '0' for d in deps):
        continue
    if len(list(receipts.glob('*/DONE'))) >= 60:
        sys.exit(60)
    p = subprocess.run(['bash', str(w / 'evidence/epschk66-20261126/tools/target.sh'), name, '31681d6e61a'])
    receipt = receipts / name
    if p.returncode or not (receipt / 'DONE').exists() or (receipt / 'exit').read_text().strip() != '0':
        sys.exit(1)
sys.exit(0)
