# Status: target not yet established
from pathlib import Path
import re,csv,json,collections,hashlib
D=Path('/home/dombarker/project-offloads/future-version-20261111/hb');out=D/'trace-layouts.tsv';rows=[];details=[]
for folder in ['runs/trace','runs/trace-native','runs/more','runs/replays2','runs/query-more']:
 for p in sorted((D/folder).glob('*.rust')):
  if folder=='runs/query-more' and p.stem!='r2f-checkpoint-prefunded-1':continue
  stack=[];ordinals=collections.Counter();paused=set()
  for line in p.read_text().splitlines():
   if not line.startswith('# log '):continue
   m=re.match(r'# log Program (\w+) invoke',line)
   if m:stack.append(m[1]);continue
   m=re.match(r'# log Program (\w+) (?:success|failed)',line)
   if m:
    if stack and stack[-1]==m[1]:stack.pop()
    continue
   vals=re.findall(r'0x[0-9a-f]+',line)
   if len(vals)!=5:continue
   v=[int(x,16) for x in vals];prog=stack[-1] if stack else '?'
   if v[0]==0x48424245464f5245:paused.add(prog)
   if v[0]==0x4842414c4c4f4300 and prog not in paused:
    ordinals[prog]+=1;rows.append(['Status: target not yet established',p.stem,prog,ordinals[prog],v[1],v[2],v[3],v[4]])
  if folder!='runs/replays2':
   details.append('Status: target not yet established\n'+str(p)+'\n'+'\n'.join(l for l in p.read_text().splitlines() if l.startswith('# log '))+'\n')
with out.open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(['status','case','program','ordinal','size','alignment','used','nonnull']);w.writerows(rows)
(D/'trace-logs.txt').write_text('\n'.join(details))
for name in ['native-transfer-000','native-withdrawal-000','pool-initialize','hb-initialize-all10-partial','deposit-0','seq-256-deposit-into-255','forest-checkpoint','transfer-settle','withdrawal-settle']:
 d=collections.defaultdict(list)
 for r in rows:
  if r[1]==name:d[r[2]].append((r[4],r[5],r[6]))
 print(name, 'allocations', {p:len(v) for p,v in d.items()}, 'max', {p:max(x[2] for x in v) for p,v in d.items()})
print('Status: target not yet established')
