#!/usr/bin/env python3
import csv, hashlib, pathlib, re, subprocess
root = pathlib.Path(__file__).resolve().parents[3]
out = root / 'evidence/epschk66-20261126'
old = '76fa70506e9'
carry_commit = '35b448e717ea25caf29cf08fcbed15aa456e22f0'
lines = subprocess.check_output(['git','diff','--name-status','527f6af9ee6^',old,'--','*.lean'],cwd=root,text=True).splitlines()
assert all(x.startswith('A\t') for x in lines)
rows = {}
for line in lines:
 p = line.split('\t')[1]; data = (root/p).read_bytes()
 assert data == subprocess.check_output(['git','show',f'{old}:{p}'],cwd=root)
 imports = re.findall(r'^import\s+([^\n]+)',data.decode(),re.M)
 imports = [x for line in imports for x in line.split()]
 name = pathlib.Path(p).stem
 rows[name] = (p,hashlib.sha256(data).hexdigest(),imports)
manifest=[]
for name in ('MANIFEST-66.tsv','MANIFEST-cert-66.tsv','MANIFEST-cert-prereqs-66.tsv'):
 with (root/'evidence/unify-20261125'/name).open() as f: manifest.extend(csv.DictReader(f,delimiter='\t'))
assert not (set(rows)&{r['module'] for r in manifest})
assert not ({x[0] for x in rows.values()}&{r['source_path'] for r in manifest})
ordered=[]; remaining=set(rows)
while remaining:
 ready=sorted(n for n in remaining if not (set(rows[n][2])&remaining))
 assert ready, remaining
 ordered.extend(ready); remaining.difference_update(ready)
def write(name, header, data):
 with (out/name).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(header); w.writerows(data)
write('CARRY.tsv',['module','source_path','sha256','imports'],[(n,rows[n][0],rows[n][1],','.join(rows[n][2])) for n in ordered])
write('MANIFEST-ADD-66.tsv',['module','rule','source_path','commit','sha256','imports'],[(n,'privacy-only',rows[n][0],carry_commit,rows[n][1],','.join(rows[n][2])) for n in ordered])
write('ORDER-ADD-66.tsv',['position','module'],[(i,n) for i,n in enumerate(ordered,1)])
write('REPAIRS.tsv',['module','old_sha256','new_sha256','change'],[])
with (root/'evidence/unify-20261125/DROPPED.tsv').open() as f: dropped=list(csv.DictReader(f,delimiter='\t'))
all_imports=[(r['module'],r['imports'].split(',')) for r in manifest]+[(n,rows[n][2]) for n in ordered]
assert all(r['reason']=='not reached by selected union import closure' for r in dropped)
write('DROPPED-STATUS.tsv',['module','imported','importers','recorded_reason_status'],[(r['module'],'yes' if (users:=[n for n,imports in all_imports if r['module'] in imports]) else 'no',','.join(users), 'does not hold' if users else 'holds: no direct importer in selected or carried modules') for r in dropped])
print(len(rows),len(dropped),sum(1 for r in dropped if any(r['module'] in imports for _,imports in all_imports)))
