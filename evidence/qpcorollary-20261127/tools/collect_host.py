#!/usr/bin/env python3
"""Emit only short receipts and successful axiom records; never raw host logs."""
import csv,json,pathlib,re
W=pathlib.Path.home()/'project-offloads/qpcorollary-20261127'
rows=[];audits=[]
for d in sorted((W/'receipts').glob('j*')):
 p=d/'ledger.tsv'
 if not p.exists():continue
 for r in csv.DictReader(p.open(),delimiter='\t'):
  rows.append(r)
  if r['exit']=='0':
   for name,axioms in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",(d/'output').read_text()):
    audits.append(dict(run=r['run'],theorem=name,axioms=', '.join(x.strip() for x in axioms.split(','))))
print(json.dumps(dict(ledger=rows,audits=audits)))
