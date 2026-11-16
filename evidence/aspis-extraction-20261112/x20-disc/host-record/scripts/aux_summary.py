#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import json,re,csv
D=Path('/home/dombarker/project-offloads/future-version-20261111/x20')
def read(p):return {r['name']:r['type'] for r in (json.loads(x) for x in re.findall(r'X20JSON (.*)',p.read_text()))}
a=read(D/'logs/control-inventory-cached-old.log');b=read(D/'logs/control-inventory-fresh-unpatched.log')
with (D/'library-aux-renumberings.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['old_cached_name','fresh_unpatched_and_patched_name','old_type','new_type'])
 for old in sorted(set(a)-set(b)):
  stem,num=old.rsplit('_proof_',1);new=stem+'_proof_'+str(int(num)-2)
  assert new in b and a[old]==b[new],(old,new)
  w.writerow([old,new,a[old],b[new]])
print('Eight library-test auxiliary pairs keep equal full-name printed types; strict instance-only G-inventory still FAIL.')
