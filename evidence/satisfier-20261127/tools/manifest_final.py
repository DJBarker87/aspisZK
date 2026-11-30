#!/usr/bin/env python3
"""Final manifest for the audit file: exactly the local modules in its import closure that are
not in artefact/selection/SELECTION.tsv, each with a successful receipt at its current bytes.
Also checks closure under imports within the selection plus the new modules."""
import csv,hashlib,pathlib,re,subprocess,sys
E=pathlib.Path('evidence/satisfier-20261127'); L=E/'lean'
ROOT='SatBoundAudit'
external=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','ProofWidgets','Plausible','ImportGraph','LeanSearchClient','Aeneas','Cli')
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
sel={r['module']:r for r in csv.DictReader(open('artefact/selection/SELECTION.tsv'),delimiter='\t') if r['rule']!='library' and r['tip_path']}
ledger=[]
for f in ('LEDGER.tsv','EPS-LEDGER.tsv','CLOSE-LEDGER.tsv'):
 ledger+=list(csv.DictReader((E/f).open(),delimiter='\t'))
for r in csv.DictReader((E/'CLEAN-LEDGER.tsv').open(),delimiter='\t'):
 r['target']=str(L/(r['module']+'.lean'));ledger.append(r)
new={};order=[];state={};problems=[];sel_seen=set()
def walk(n,chain=()):
 if n.split('.')[0] in external:return
 local=L/(n+'.lean')
 if local.exists():
  if n in sel:problems.append('local module also selected: '+n);return
  if state.get(n)==2:return
  if state.get(n)==1:problems.append('cycle at '+n);return
  state[n]=1
  data=local.read_bytes();imps=imports(data.decode())
  for m in imps:walk(m)
  digest=hashlib.sha256(data).hexdigest();rel=str(local)
  hits=[r for r in ledger if r['target']==rel and r['exit']=='0' and r['source_sha256']==digest]
  if not hits:problems.append('no successful receipt at current bytes: '+n)
  rev=hits[-1]['source_revision'] if hits else ''
  new[n]=(n,'privacy-only',rel,rev,digest,','.join(imps));order.append(n);state[n]=2
 elif n in sel:
  if n in sel_seen:return
  sel_seen.add(n)
  r=sel[n];data=subprocess.check_output(['git','show','HEAD:'+r['tip_path']])
  if hashlib.sha256(data).hexdigest()!=r['sha256']:problems.append('selected bytes differ: '+n)
  for m in imports(data.decode()):walk(m)
 else:problems.append('import not in selection or new set: '+n)
sys.setrecursionlimit(100000)
walk(ROOT)
with (E/'MANIFEST-ADD-SAT-66.tsv').open('w') as f:
 w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(('module','rule','source_path','commit','sha256','imports'));w.writerows(new[n] for n in order)
with (E/'ORDER-ADD-SAT-66.tsv').open('w') as f:
 f.write('position\tmodule\n')
 for i,n in enumerate(order,1):f.write(f'{i}\t{n}\n')
allsat=sorted(p.stem for p in L.glob('*.lean'))
with (E/'NOT-IN-MANIFEST.tsv').open('w') as f:
 f.write('module\treason\n')
 for n in allsat:
  if n in new:continue
  if n.endswith('Probe') or n.endswith('ProbeB'):why='diagnostic probe from a failed or superseded attempt; outside the headline closure (replacements in CLOSE-ATTEMPTS.tsv)'
  elif n.endswith('Audit'):why='earlier audit file, superseded by SatBoundAudit'
  else:why='earlier-pass module not imported by anything in the closure of '+ROOT+' (its result is not used by the final chain); compiled earlier, receipt retained, not manifested'
  f.write(f'{n}\t{why}\n')
print('new modules:',len(order),'| selected modules reached:',len(sel_seen),'| problems:',len(problems))
for p in problems:print(' ',p)
sys.exit(1 if problems else 0)
