#!/usr/bin/env python3
"""Status: target not yet established. Cover every accepted unpatched settlement observation."""
import csv,json,sys
from pathlib import Path
B=Path(sys.argv[1]);expected=set()
D=B/'results/litesvm-final-1'
for p in (D/'base').glob('*.rust'):
 spec=json.loads((D/'specs/base'/(p.stem+'.spec.json')).read_text())
 if '\nresult ok\n' in p.read_text() and spec.get('verifier',{}).get('program'):
  expected.add('cases:'+p.stem)
f3=json.loads((B/'results/f3-final-1/base/runs.json').read_text())
for row in f3['runs']:
 if not any(op in row['name'] for op in ['transfer','withdrawal']):continue
 for budget,key in [('raised','deployed'),('1400000','deployed_at_1400000')]:
  if row[key]['error'] is None:expected.add('f3:'+row['name']+':'+budget)
rows=list(csv.DictReader((B/'results/heap-replay-2/heap.tsv').open(),delimiter='\t'))
assert rows and expected
keys=[r['case'] for r in rows]
def validate(keys):
 assert len(keys)==len(set(keys)),'duplicate heap observation'
 assert set(keys)==expected,('accepted-settlement heap coverage',sorted(expected-set(keys)),sorted(set(keys)-expected))
for name,plant in [('missing accepted settlement',keys[1:]),('duplicate observation',keys+[keys[0]])]:
 try:validate(plant)
 except AssertionError:print(name+' plant: rejected')
 else:raise AssertionError(name+' plant escaped')
validate(keys)
print('Status: target not yet established')
print('gate (R2IB-runtime-heap-coverage): pass;',len(keys),'accepted unpatched settlement observations all measured on all three versions')
