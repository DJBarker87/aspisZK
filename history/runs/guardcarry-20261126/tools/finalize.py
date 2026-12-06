#!/usr/bin/env python3
import csv,hashlib,pathlib,subprocess
R=pathlib.Path(__file__).resolve().parents[3];E=R/'evidence/guardcarry-20261126'
def read(n):
 with (E/n).open() as f:return list(csv.DictReader(f,delimiter='\t'))
def write(n,fields,rows):
 with (E/n).open('w') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(fields);w.writerows(rows)
c=read('CLOSURE.tsv'); carry=read('CARRY.tsv');status={r['module']:r['status'] for r in read('STATUS.tsv')};sel={r['module'] for r in c if r['kind']=='selected'}; by={r['module']:r for r in c};completed=[r for r in carry if status.get(r['module'])=='compiled'];pos={r['module']:i for i,r in enumerate(completed)}; missing=[]
proc=subprocess.Popen(['git','cat-file','--batch'],cwd=R,stdin=subprocess.PIPE,stdout=subprocess.PIPE)
def committed(path):
 proc.stdin.write(('HEAD:'+path+'\n').encode());proc.stdin.flush();h=proc.stdout.readline().split();assert len(h)==3,(path,h)
 d=proc.stdout.read(int(h[2]));assert proc.stdout.read(1)==b'\n';return d
for r in c:
 d=committed(r['path']) if r['kind']=='selected' else (R/r['path']).read_bytes();assert hashlib.sha256(d).hexdigest()==r['sha256'],r['module']
 for dep in r['imports'].split(','):
  if not dep or dep.startswith(('Mathlib.','Lean.','Init.','Aeneas.','Std.')) or dep in ('Mathlib','Lean','Init','Aeneas','Std','all'):continue
  if dep not in by:missing.append((r['module'],dep,'missing'))
  if r['module'] in pos and dep in pos and pos[dep]>=pos[r['module']]:missing.append((r['module'],dep,'order'))
proc.terminate()
write('IMPORT-CHECK.tsv',['module','dependency','issue'],missing)
write('MANIFEST-ADD-GUARD-66.tsv',['module','rule','source_path','commit','sha256','imports'],[(r['module'],'privacy-only',r['source_path'],'ec7a9953bc2226a584b41c9a669e278e05b8f34a',r['sha256'],r['imports']) for r in completed])
write('ORDER-ADD-GUARD-66.tsv',['position','module','kind'],[(i,r['module'],'privacy-only') for i,r in enumerate(completed,1)])
assert not missing and len(completed)==len(carry)
assert set(pos)=={r['module'] for r in c if r['kind']=='carry'}
assert all(r['status']=='ok' and 'sorryAx' not in r['axioms'] for r in read('AUDIT-66.tsv'))
print('compiled',len(completed),'of',len(carry),'selected',len(sel),'missing/order errors',len(missing),'uncompiled',len(carry)-len(completed))
