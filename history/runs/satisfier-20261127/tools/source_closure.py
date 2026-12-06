#!/usr/bin/env python3
"""Use inherited selected bindings, then new modules, to record source closure."""
import csv,glob,hashlib,pathlib,re,subprocess
E=pathlib.Path('evidence/satisfier-20261127')
external=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Aeneas')
by={}
files=sorted(glob.glob('evidence/unify-20261125/MANIFEST*-66.tsv'))+['evidence/epschk66-20261126/MANIFEST-ADD-66.tsv','evidence/p4carry-20261126/MANIFEST-ADD-P4-66.tsv','evidence/clean-20261126/MANIFEST-ADD-CLEAN-66.tsv',str(E/'MANIFEST-ADD-SAT-66.tsv')]
for file in files:
 for row in csv.DictReader(open(file),delimiter='\t'):
  if row['module'] in by:assert by[row['module']]['source_path']==row['source_path'],row['module']
  by[row['module']]=row
seen={};ordered=[]
def imports(text):
 clean=[];depth=0;i=0
 while i<len(text):
  pair=text[i:i+2]
  if pair=='/-':depth+=1;i+=2;continue
  if depth and pair=='-/':depth-=1;i+=2;continue
  if not depth:clean.append(text[i])
  i+=1
 ans=[]
 for line in ''.join(clean).splitlines():
  line=line.split('--')[0].strip()
  if not line or line in ('module','prelude'):continue
  m=re.match(r'(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)$',line)
  if not m:break
  ans.extend(m[1].split())
 return ans
def walk(n):
 if n in seen or n.split('.')[0] in external:return
 row=by[n];path=row['source_path']
 data=subprocess.check_output(['git','show','HEAD:'+path])
 assert hashlib.sha256(data).hexdigest()==row['sha256'],n
 seen[n]=True;imps=imports(data.decode())
 for m in imps:walk(m)
 ordered.append((n,path,row['sha256'],','.join(imps)))
for row in csv.DictReader((E/'MANIFEST-ADD-SAT-66.tsv').open(),delimiter='\t'):walk(row['module'])
with (E/'CLOSURE-SAT-66.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','source_path','sha256','imports'))
 for row in ordered:
  if row[-1]=='':f.write('\t'.join(row[:-1])+'\t""\n')
  else:w.writerow(row)
print('Selected source closure:',len(ordered),'modules; missing 0; ambiguous 0')
