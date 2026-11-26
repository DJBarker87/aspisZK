#!/usr/bin/env python3
import csv, hashlib, pathlib, re, subprocess, sys, os
from collections import defaultdict
R=pathlib.Path(__file__).resolve().parents[3]; E=R/'evidence/p4carry-20261126'; preview=os.environ.get('P4_PREVIEW')=='1'; E=E/'preview' if preview else E; E.mkdir(exist_ok=True); rev='149c3919a0b'
def git(*a): return subprocess.check_output(['git',*a],cwd=R)
paths=git('ls-tree','-r','--name-only',rev).decode().splitlines(); by=defaultdict(list)
for p in paths:
 if p.endswith('.lean'): by[pathlib.PurePosixPath(p).stem].append(p)
selected={}
for p in [*sorted((R/'evidence/unify-20261125').glob('MANIFEST*-66.tsv')),R/'evidence/epschk66-20261126/MANIFEST-ADD-66.tsv']:
 for row in csv.DictReader(p.open(),delimiter='\t'):
  n=row['module']
  if n in selected and selected[n]['sha256']!=row['sha256']: raise ValueError('conflicting selected '+n)
  selected[n]=row
bindings={r['module']:r['source_path'] for r in csv.DictReader((R/'evidence/p4carry-20261126/SOURCE-BINDINGS.tsv').open(),delimiter='\t')}
dropped={r['module']:r['source_path'] for r in csv.DictReader((R/'evidence/unify-20261125/DROPPED.tsv').open(),delimiter='\t')}
roots=['AspisPrivacyCertificate63_68an','AspisPrivacyCertificate63_69d','AspisPrivacyCertificate63_69f','AspisPrivacyCertificate63_69g','AspisPrivacyCertificate63_69lw','AspisPrivacyCertificate63_69x']
proc=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def read(p):
 proc.stdin.write((rev+':'+p+'\n').encode()); proc.stdin.flush(); h=proc.stdout.readline().decode().strip().split()
 if len(h)!=3: raise ValueError((p,h))
 data=proc.stdout.read(int(h[2])); assert proc.stdout.read(1)==b'\n'; return data
def imports(data):
 text=data.decode(); clean=[]; depth=0; i=0
 while i<len(text):
  if text[i:i+2]=='/-': depth+=1; i+=2
  elif depth and text[i:i+2]=='-/': depth-=1; i+=2
  elif not depth and text[i:i+2]=='--':
   j=text.find('\n',i); i=len(text) if j<0 else j
  else:
   clean.append(text[i] if not depth or text[i]=='\n' else ' '); i+=1
 return [x for line in re.findall(r'^import[ \t]+([^\n]+)', ''.join(clean),re.M) for x in line.split() if x != 'all']
seen={}; missing=set(); ambiguous={}; selected_boundary=set(); todo=roots[:]
while todo:
 n=todo.pop()
 if n.startswith(('Mathlib.', 'Lean.', 'Init.', 'Aeneas.')) or n in ('Mathlib','Lean','Aeneas','Init','Std','all'): continue
 if n in seen or n in missing: continue
 candidates=[p for p in by.get(n.split('.')[-1],[]) if p.endswith(n.replace('.','/')+'.lean')]
 exact='lean/'+n.replace('.','/')+'.lean'
 if exact in candidates: p=exact
 elif n in selected and selected[n]['source_path'] in candidates: p=selected[n]['source_path']
 elif n in dropped and dropped[n] in candidates: p=dropped[n]
 elif n in bindings and bindings[n] in candidates: p=bindings[n]
 elif len(candidates)==1: p=candidates[0]
 elif len([x for x in candidates if x.startswith('docs/research/100bit-spend-path-20261013/lean/')]) == 1: p=next(x for x in candidates if x.startswith('docs/research/100bit-spend-path-20261013/lean/'))
 elif n in selected and candidates and len({hashlib.sha256(read(c)).digest() for c in candidates})==1: p=candidates[0]
 elif n in selected and len([c for c in candidates if c in ['docs/research/v8-full-view-zk-20260912/lean/'+n.replace('.','/')+'.lean','docs/research/v8-fs-generic-20261006/lean/'+n.replace('.','/')+'.lean','docs/research/100bit-spend-path-20261013/lean/'+n.replace('.','/')+'.lean']])==1: p=next(c for c in candidates if c in ['docs/research/v8-full-view-zk-20260912/lean/'+n.replace('.','/')+'.lean','docs/research/v8-fs-generic-20261006/lean/'+n.replace('.','/')+'.lean','docs/research/100bit-spend-path-20261013/lean/'+n.replace('.','/')+'.lean'])
 elif n in selected:
  selected_boundary.add((n,selected[n]['source_path'],(','.join(candidates) or '(none)'))); continue
 elif not candidates: missing.add(n); continue
 else: ambiguous[n]=candidates; continue
 data=read(p); im=imports(data); seen[n]=(p,data,im)
 todo.extend(im)
proc.terminate()
carry={n:v for n,v in seen.items() if n not in selected}; remain=set(carry); order=[]
while remain:
 ready=sorted(n for n in remain if not (set(carry[n][2])&remain))
 if not ready: raise ValueError('cycle '+str(sorted(remain)))
 order+=ready; remain.difference_update(ready)
def write(name,header,rows):
 with (E/name).open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n'); w.writerow(header); w.writerows(rows)
write('CARRY.tsv',['module','source_path','source_commit','sha256','imports'],[(n,carry[n][0],rev,hashlib.sha256(carry[n][1]).hexdigest(),','.join(carry[n][2])) for n in order])
write('ORDER.tsv',['position','module'],enumerate(order,1))
diffs=[]
for n,(p,data,im) in sorted(seen.items()):
 if n in selected and hashlib.sha256(data).hexdigest()!=selected[n]['sha256']:
  new=git('show','HEAD:'+selected[n]['source_path']).decode(errors='replace'); old=data.decode(errors='replace')
  pat=r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+([\w.']+)"
  decl=sorted(set(re.findall(pat,old))-set(re.findall(pat,new)))
  old_import=set(re.findall(r'^import\s+([^\n]+)',old,re.M)); new_import=set(re.findall(r'^import\s+([^\n]+)',new,re.M)); extra=sorted(old_import-new_import)
  assessment=('source-only declarations: '+','.join(decl)+'; source-only imports: '+','.join(extra)) if decl or extra else 'no source-only declaration names or import lines detected; content differs'
  diffs.append((n,p,hashlib.sha256(data).hexdigest(),selected[n]['source_path'],selected[n]['sha256'],assessment))
write('SAME-NAME.tsv',['module','source_path','source_sha256','selected_path','selected_sha256','assessment'],diffs)
write('SOURCE-BOUNDARY.tsv',['module','selected_path','source_candidates'],sorted(selected_boundary))
write('UNRESOLVED.tsv',['kind','module','candidates'],[('missing',n,'') for n in sorted(missing)]+[('ambiguous',n,','.join(p)) for n,p in sorted(ambiguous.items())])
print('carry',len(carry),'selected in source closure',len(seen)-len(carry),'different',len(diffs),'unresolved',len(missing),len(ambiguous))
for n in ([] if preview else order):
 p,data,_=carry[n]; dest=R/p
 if dest.exists() and dest.read_bytes()!=data: raise ValueError('existing path differs: '+p)
 dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(data)
