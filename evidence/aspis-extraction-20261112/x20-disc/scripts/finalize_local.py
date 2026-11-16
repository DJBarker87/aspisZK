#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import csv,gzip,hashlib,json,re
E=Path(__file__).resolve().parent.parent/'host-record'
def read(p):return {r['name']:r['type'] for r in (json.loads(x) for x in re.findall(r'X20JSON (.*)',p.read_text()))}
a=read(E/'logs/control-inventory-cached-old.log');b=read(E/'logs/control-inventory-fresh-unpatched.log')
with (E/'library-aux-renumberings.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['old_cached_name','fresh_unpatched_and_patched_name','old_type','new_type'])
 for old in sorted(set(a)-set(b)):
  stem,num=old.rsplit('_proof_',1);new=stem+'_proof_'+str(int(num)-2)
  assert new in b and a[old]==b[new],(old,new);w.writerow([old,new,a[old],b[new]])
(E/'aux-summary.txt').write_text('Eight library-test auxiliary pairs keep equal full-name printed types; strict instance-only G-inventory still FAIL.\n')
(E/'g-inventory-report.txt').write_text('Status: target not yet established. Strict real G-inventory FAIL; gate allowance unchanged.\n'+(E/'receipts/X20-gate-inventory-03/stdout.log').read_text())
with (E/'download-validation.txt').open('w') as out:
 out.write('Status: target not yet established. Local artifact integrity check, no Lean execution.\n')
 for prog,count in [('verifier',263113),('pool',259869)]:
  for mode in ['old','new']:
   p=E/f'audit4/{prog}-{mode}.jsonl.gz';n=0
   with gzip.open(p,'rt') as f:
    for line in f:
     assert line.startswith('X20JSON ');r=json.loads(line.removeprefix('X20JSON '));assert set(r)=={'name','type'};n+=1
   assert n==count,(p,n);out.write(f'{p.name}: valid gzip/JSONL, {n} constants\n')
(E/'STATUS.txt').write_text('Status: target not yet established. Tool record, nothing proved. Every artifact inherits this status. Strict G-inventory FAIL. All 19 host attempts completed; the delayed archive-only scope finished after the initial local download. No Lean ran on the Mac.\n')
with (E/'collected.sha256').open('w') as out:
 for p in sorted(E.rglob('*')):
  if not p.is_file() or p==E/'collected.sha256':continue
  h=hashlib.sha256()
  with p.open('rb') as f:
   for chunk in iter(lambda:f.read(1024*1024),b''):h.update(chunk)
  out.write(h.hexdigest()+'  '+str(p.relative_to(E))+'\n')
print('Local collection and integrity checks complete')
