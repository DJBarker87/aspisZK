#!/usr/bin/env python3
"""Create the additive manifest after the phase-two status is collected."""
import csv,hashlib,pathlib,subprocess,sys
R=pathlib.Path(__file__).resolve().parents[3];E=R/'evidence/p4carry-20261126'
def read(p):
 with p.open() as f:return list(csv.DictReader(f,delimiter='\t'))
def write(p,header,rows):
 with p.open('w',newline='') as f:
  w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(header);w.writerows(rows)
closure=read(E/'CLOSURE-2.tsv'); by={r['module']:r for r in closure}; order=[r['module'] for r in read(E/'ORDER-2.tsv')];new={r['module'] for r in read(E/'CARRY-2.tsv')};prior={r['module']:r for r in read(E/'MANIFEST-ADD-P4-66.tsv')};status={r['module']:r['status'] for r in read(E/'STATUS-2.tsv')};revision=sys.argv[1]; bad=[];result=[]
for n in order:
 r=by[n]; p=R/r['path']; h=hashlib.sha256(p.read_bytes()).hexdigest()
 if h!=r['sha256']:raise ValueError('changed source '+n)
 if n in new:
  if status.get(n)!='compiled':bad.append((n,status.get(n,'not attempted')));continue
  commit=revision
 else:
  if n not in prior or prior[n]['sha256']!=h:raise ValueError('phase-one receipt missing or changed '+n)
  commit=prior[n]['commit']
 result.append((n,'privacy-only',r['path'],commit,h,r['imports']))
write(E/'MANIFEST-ADD-P4-66.tsv',['module','rule','source_path','commit','sha256','imports'],result)
write(E/'ORDER-ADD-P4-66.tsv',['position','module'],[(i,r[0]) for i,r in enumerate(result,1)])
write(E/'FAILED-P4-66.tsv',['module','status'],bad)
external=lambda n: n.startswith(('Mathlib.','Lean.','Init.','Aeneas.','Std.')) or n in ('Mathlib','Lean','Aeneas','Init','Std','all')
missing=[(r['module'],d) for r in closure for d in r['imports'].split(',') if d and not external(d) and d not in by]
not_compiled=[(r['module'],d) for r in closure for d in r['imports'].split(',') if d in by and by[d]['kind']=='carry' and d not in {x[0] for x in result}]
write(E/'IMPORT-CHECK-2.tsv',['module','missing_import'],missing+not_compiled)
print('manifest',len(result),'failed or pending',len(bad),'unresolved import edges',len(missing+not_compiled))
