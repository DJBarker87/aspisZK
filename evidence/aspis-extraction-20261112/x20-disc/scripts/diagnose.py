#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import json,re,csv
D=Path('/home/dombarker/project-offloads/future-version-20261111/x20')
for prog in ['verifier','pool']:
 def read(mode):return {r['name']:r['type'] for r in (json.loads(x.removeprefix('X20JSON ')) for x in (D/f'audit4/{prog}-{mode}.jsonl').read_text().splitlines())}
 a=read('old');b=read('new');removed=set(a)-set(b);added=set(b)-set(a);changed={n for n in set(a)&set(b) if a[n]!=b[n]}
 with (D/f'inventory-differences-{prog}.tsv').open('w') as f:
  w=csv.writer(f,delimiter='\t');w.writerow(['kind','name','old_type','new_type'])
  for n in sorted(removed):w.writerow(['removed',n,a[n],''])
  for n in sorted(added):w.writerow(['added',n,'',b[n]])
  for n in sorted(changed):w.writerow(['type_changed',n,a[n],b[n]])
 print(prog,'removed',len(removed),'added',len(added),'type_changed',len(changed))
 bad=[n for n in sorted(removed) if not n.split('.')[-1].startswith('instDiscriminant')]
 print('Non-instance removals:',bad)
 for n in sorted(added):
  if not n.endswith('.instDiscriminant'):print('Non-instance addition:',n)
 for n in sorted(changed):print('Changed type:',n)
 # Diagnostic instance pairing, not a pass of G-inventory.
 mapping=[]
 for n in sorted(removed):
  if not n.split('.')[-1].startswith('instDiscriminant'):continue
  matches=[x for x in added if x.endswith('.instDiscriminant') and b[x]==a[n]]
  assert len(matches)==1,(n,matches);mapping.append([n,matches[0],a[n]])
 with (D/f'renamed-{prog}.tsv').open('w') as f:
  w=csv.writer(f,delimiter='\t');w.writerow(['old','new','type']);w.writerows(mapping)
 with (D/f'read-discriminant-{prog}.tsv').open('w') as f:
  w=csv.writer(f,delimiter='\t');w.writerow(['name','old_type','new_type'])
  for n in sorted(a):
   if n.endswith('.read_discriminant'):
    assert n in b and a[n]==b[n],n;w.writerow([n,a[n],b[n]])
 print('Diagnostic paired instances',len(mapping),'; all read_discriminant names/types unchanged; strict inventory is FAIL')
