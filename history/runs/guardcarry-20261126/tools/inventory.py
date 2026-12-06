#!/usr/bin/env python3
import csv, hashlib, pathlib, re, subprocess
from collections import defaultdict
R=pathlib.Path(__file__).resolve().parents[3]; E=R/'evidence/guardcarry-20261126'; rev='9148bce9487'
def git(*args): return subprocess.check_output(['git',*args],cwd=R)
def rows(p):
 with p.open() as f: return list(csv.DictReader(f,delimiter='\t'))
def write(name,fields,data):
 with (E/name).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(fields);w.writerows(data)
sel={}
for p in [*sorted((R/'evidence/unify-20261125').glob('MANIFEST*-66.tsv')),R/'evidence/epschk66-20261126/MANIFEST-ADD-66.tsv',R/'evidence/p4carry-20261126/MANIFEST-ADD-P4-66.tsv']:
 for row in rows(p):
  if row['module'] in sel and sel[row['module']]['sha256']!=row['sha256']: raise ValueError(row['module'])
  sel[row['module']]=row
old={}; bindings={r['module']:r['source_path'] for r in rows(R/'evidence/p4carry-20261126/SOURCE-BINDINGS.tsv')}; dropped={r['module']:r['source_path'] for r in rows(R/'evidence/unify-20261125/DROPPED.tsv')}
paths=git('ls-tree','-r','--name-only',rev).decode().splitlines();by=defaultdict(list)
for p in paths:
 if p.endswith('.lean'):by[pathlib.PurePosixPath(p).stem].append(p)
proc=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def read(p, revision=rev):
 proc.stdin.write((revision+':'+p+'\n').encode());proc.stdin.flush(); h=proc.stdout.readline().split()
 if len(h)!=3: raise ValueError((p,h))
 d=proc.stdout.read(int(h[2]));assert proc.stdout.read(1)==b'\n';return d
def imports(data):
 t=data.decode(); clean=[];depth=0;i=0
 while i<len(t):
  if t[i:i+2]=='/-':depth+=1;i+=2
  elif depth and t[i:i+2]=='-/':depth-=1;i+=2
  elif not depth and t[i:i+2]=='--':
   j=t.find('\n',i);i=len(t) if j<0 else j
  else:clean.append(t[i] if not depth or t[i]=='\n' else ' ');i+=1
 return [x for line in re.findall(r'^import[ \t]+([^\n]+)',''.join(clean),re.M) for x in line.split() if x!='all']
roots=['GuardModelInstance','GuardModelPublicTrace','GuardModelPublicLayoutAudit','GuardModelNonVacuityCandidate','GuardModelNonVacuityPadding','GuardModelNonVacuityPublic','GuardModelNonVacuityCharts']; seen={};missing=[];amb=[];todo=roots[:]
while todo:
 n=todo.pop()
 if n.startswith(('Mathlib.','Lean.','Init.','Aeneas.','Std.')) or n in ('Mathlib','Lean','Aeneas','Init','Std','all') or n in seen:continue
 if n in sel:
  p=sel[n]['source_path'];data=read(p,'HEAD')
  if hashlib.sha256(data).hexdigest()!=sel[n]['sha256']:raise ValueError('selected hash '+n)
 else:
  candidates=[p for p in by.get(n.split('.')[-1],[]) if p.endswith(n.replace('.','/')+'.lean')]
  opts=['lean/'+n.replace('.','/')+'.lean',old.get(n,{}).get('source_path'),dropped.get(n),bindings.get(n)]
  p=next((x for x in opts if x in candidates),None)
  if not p and len(candidates)==1:p=candidates[0]
  if not p:
   (missing if not candidates else amb).append((n,','.join(candidates)));continue
  data=(R/p).read_bytes() if n in old and (R/p).exists() else read(p)
 seen[n]=(p,data,imports(data));todo.extend(seen[n][2])
carry={n:v for n,v in seen.items() if n not in sel};remain=set(carry);order=[]
while remain:
 ready=sorted(n for n in remain if not set(carry[n][2])&remain)
 if not ready:raise ValueError('cycle '+str(sorted(remain)))
 order+=ready;remain.difference_update(ready)
sha=lambda d:hashlib.sha256(d).hexdigest()
write('CLOSURE.tsv',['module','kind','path','sha256','imports'],[(n,'selected' if n in sel else 'carry',p,sha(d),','.join(im)) for n,(p,d,im) in sorted(seen.items())])
write('UNRESOLVED.tsv',['module','candidates'],missing+amb)
write('CARRY.tsv',['module','source_path','source_commit','sha256','imports'],[(n,carry[n][0],rev,sha(carry[n][1]),','.join(carry[n][2])) for n in order if n not in old])
write('ORDER.tsv',['position','module'],enumerate(order,1))
proc.terminate()
for n in order:
 if n not in old:
  p,d,_=carry[n];dest=R/p
  if dest.exists() and dest.read_bytes()!=d:raise ValueError('existing '+p)
  dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(d)
print('closure',len(seen),'selected',len(seen)-len(carry),'carry',len(carry),'new',len(set(carry)-set(old)),'outside',len(set(old)-set(carry)),'missing',missing,'ambiguous',amb)
