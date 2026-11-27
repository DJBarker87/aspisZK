#!/usr/bin/env python3
"""Walk committed selected sources, preserving the single published binding per module."""
import csv,hashlib,io,pathlib,re,subprocess,sys,collections
rev=sys.argv[1];E=pathlib.Path('evidence/qpcorollary-20261127')
def git(*args):return subprocess.check_output(['git',*args])
rev=git('rev-parse',rev).decode().strip()
files=git('ls-tree','-r','--name-only',rev).decode().splitlines();sources=[p for p in files if p.endswith('.lean')]
by=collections.defaultdict(list)
for p in sources:by[pathlib.PurePosixPath(p).stem].append(p)
sel=list(csv.DictReader(io.StringIO(git('show',rev+':artefact/selection/SELECTION.tsv').decode()),delimiter='\t'))
chosen={r['module']:r.get('tip_path') or r['source_path'] for r in sel}
external={'Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Aeneas'}
roots=['QPCModel','QPCBinding','QPCNative','QPCCorollary','QPCConverseCore','QPCAudit']
seen={};active=set();ordered=[]
def visit(m):
 if m.split('.')[0] in external:return
 if m in seen:return
 assert m not in active,('cycle',m)
 active.add(m)
 p=chosen.get(m)
 if not p:
  candidates=[p for p in by.get(m.split('.')[-1],[]) if p.endswith(m.replace('.','/')+'.lean')]
  assert len(candidates)==1,(m,candidates)
  p=candidates[0]
 assert p in files,(m,p)
 b=git('show',rev+':'+p);digest=hashlib.sha256(b).hexdigest()
 imps=[]; depth=0
 for line in b.decode().splitlines():
  line=line.strip()
  if depth:
   depth=max(0,depth+line.count('/-')-line.count('-/'));continue
  if line.startswith('/-'):
   depth=max(0,line.count('/-')-line.count('-/'));continue
  if not line or line.startswith('--') or line in ('module','prelude'):continue
  match=re.match(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(\S+)',line)
  if not match:break
  imps.append(match.group(1))
 for d in imps:visit(d)
 r=dict(module=m,source_path=p,sha256=digest,imports=','.join(imps))
 seen[m]=r;ordered.append(r);active.remove(m)
for m in roots:visit(m)
with (E/'CLOSURE-QPC-66.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=['module','source_path','sha256','imports'],delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(ordered)
print('Selected source closure:',len(seen),'missing 0; ambiguous selected bindings 0; revision',rev)
