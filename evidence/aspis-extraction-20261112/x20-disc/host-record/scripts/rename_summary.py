#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import csv
D=Path('/home/dombarker/project-offloads/future-version-20261111/x20')
rows={}
for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
 with (D/f'renamed-{prog}.tsv').open() as f:r=list(csv.DictReader(f,delimiter='\t'))
 owned=[x for x in r if x['new'].startswith(ns+'.')];rows[prog]={x['old']:x for x in owned}
 with (D/f'read-discriminant-{prog}.tsv').open() as f:helpers=list(csv.DictReader(f,delimiter='\t'))
 assert all(x['old_type']==x['new_type'] for x in helpers)
 print(prog,'program instances',len(owned),'library-test instances',len(r)-len(owned),'read_discriminant constants',len(helpers),'unchanged names/types')
common=set(rows['verifier'])&set(rows['pool']);assert len(common)==16
with (D/'collision-renames.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t');w.writerow(['old_global','verifier_new','verifier_type','pool_new','pool_type'])
 for n in sorted(common):
  a=rows['verifier'][n];b=rows['pool'][n];w.writerow([n,a['new'],a['type'],b['new'],b['type']])
print('Cross-program colliding old globals:',len(common),'(each now has two program-qualified instance names). Strict G-inventory remains FAIL on library auxiliary names.')
