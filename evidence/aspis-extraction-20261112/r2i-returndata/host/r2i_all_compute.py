#!/usr/bin/env python3
"""Status: target not yet established. Inventory every numeric compute field of
round-gate JSON files, with matching head and frozen JSON-pointer values.
No budget verdict is inferred from this inventory (r2i_compute supplies that).
"""
import csv,json,sys
from pathlib import Path
round_,head,frozen,out=map(Path,sys.argv[1:])
keys={'transaction_cu','pool_cu','verifier_cu','compute_units_consumed','compute_units','units','compute','consumed'}
def walk(value,path=''):
 if isinstance(value,dict):
  for k,v in value.items():
   p=path+'/'+k
   if k in keys and isinstance(v,(int,float)) and not isinstance(v,bool):yield p,v
   yield from walk(v,p)
 elif isinstance(value,list):
  for i,v in enumerate(value):yield from walk(v,path+'/'+str(i))
def loaded(path):return dict(walk(json.loads(path.read_text()))) if path.exists() else {}
rows=[]
for p in sorted(round_.glob('*.json')):
 r,h,f=loaded(p),loaded(head/p.name),loaded(frozen/p.name)
 for path,value in r.items():rows.append(dict(status='Status: target not yet established',file=p.name,json_pointer=path,round=value,head=h.get(path,''),frozen=f.get(path,''),delta_from_head=value-h[path] if path in h else ''))
assert rows
with out.open('w') as f:
 w=csv.DictWriter(f,fieldnames=list(rows[0]),delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
print('Status: target not yet established');print('numeric compute fields',len(rows))
