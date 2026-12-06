#!/usr/bin/env python3
"""Check selected source bindings and emit the exact source import closure."""
import csv, glob, hashlib, pathlib, re, subprocess
P=pathlib.Path('.')
E=P/'evidence/clean-20261126'
external=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Aeneas')
by={}
for f in sorted(glob.glob('evidence/unify-20261125/MANIFEST*-66.tsv'))+['evidence/epschk66-20261126/MANIFEST-ADD-66.tsv','evidence/p4carry-20261126/MANIFEST-ADD-P4-66.tsv']:
 for r in csv.DictReader(open(f),delimiter='\t'):
  old=by.get(r['module'])
  if old and old['source_path']!=r['source_path']: raise ValueError('ambiguous selected binding '+r['module'])
  by[r['module']]=r
for f in (E/'lean').glob('*.lean'):
 by[f.stem]={'module':f.stem,'source_path':str(f),'sha256':hashlib.sha256(f.read_bytes()).hexdigest()}
seen={}; visiting=set(); ordered=[]
def walk(n):
 if n.split('.')[0] in external or n in seen: return
 if n in visiting: raise ValueError('cycle '+n)
 visiting.add(n)
 r=by[n]; p=P/r['source_path']; data=p.read_bytes()
 if hashlib.sha256(data).hexdigest()!=r['sha256']: raise ValueError('hash mismatch '+n)
 text=re.sub(r'/\*.*?\*/','',data.decode(),flags=re.S)
 # Nested Lean block comments are stripped before reading the import header.
 clean=[]; depth=0; i=0
 while i < len(text):
  pair=text[i:i+2]
  if pair=='/-': depth+=1; i+=2; continue
  if depth and pair=='-/': depth-=1; i+=2; continue
  if not depth: clean.append(text[i])
  i+=1
 imports=[]
 for line in ''.join(clean).splitlines():
  line=line.split('--')[0].strip()
  if not line or line in ('module','prelude'): continue
  match=re.match(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)$',line)
  if not match: break
  imports.extend(match.group(1).split())
 for m in imports: walk(m)
 seen[n]=dict(module=n,source_path=r['source_path'],sha256=r['sha256'],imports=','.join(imports))
 visiting.remove(n); ordered.append(seen[n])
for root in ('OneSpendModel','OneSpendTransport','OneSpendEnumeration','OneSpendFinal','OneSpendBound','OneSpendAudit'): walk(root)
with (E/'CLOSURE-CLEAN-66.tsv').open('w') as f:
 w=csv.DictWriter(f,fieldnames=['module','source_path','sha256','imports'],delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(ordered)
print(f'selected source closure: {len(ordered)}; missing 0; ambiguous 0')
