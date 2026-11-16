#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import re,csv
D=Path('/home/dombarker/project-offloads/future-version-20261111/x20')
types={}
for prog in ['verifier','pool']:
 with (D/f'read-discriminant-{prog}.tsv').open() as f:
  for r in csv.DictReader(f,delimiter='\t'):types[r['name']]=r
lines=(D/'proof-sites.txt').read_text().splitlines();files=set()
with (D/'proof-site-types.tsv').open('w') as f:
 writer=csv.writer(f,delimiter='\t');writer.writerow(['ref','file','line','name','old_type','new_type'])
 for s in lines:
  ref,path,line,code=s.split(':',3);files.add(path)
  found=re.findall(r'[\w.]*read_discriminant',code)
  for n in found:
   if n=='read_discriminant':names=['Aeneas.Std.Discriminant.read_discriminant']
   else:names=[x for x in types if x.endswith('.'+n)]
   assert names,(path,line,n)
   for name in names:
    r=types[name];assert r['old_type']==r['new_type'];writer.writerow([ref,path,line,name,r['old_type'],r['new_type']])
print('Proof use list:',len(lines),'matching lines in',len(files),'files. Every referenced generated helper and class projection has identical old/new types.')
print('Brief said 16 sites; selected landed research ref contains 15 matching lines, retained without inventing a sixteenth.')
