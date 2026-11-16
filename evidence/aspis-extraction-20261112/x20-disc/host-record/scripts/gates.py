#!/usr/bin/env python3
# Status: target not yet established. Tool record, nothing proved.
from pathlib import Path
import json,re,hashlib,sys,copy,os,csv
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'x20';B=W/'x3/aeneas-src/backends/lean';L=D/'aeneas-lib'
if sys.argv[1] in ['inventory','elab'] and not os.environ.get('FV_CPUS'):
 os.execvp('bash',['bash',str(W/'fv_slot.sh'),'X20-gate-'+sys.argv[1]+'-03','1200','python3',__file__,sys.argv[1]])
def plant(label,f):
 try:f()
 except (AssertionError,ValueError,KeyError):print(label+' plant REJECTED',flush=True)
 else:raise RuntimeError(label+' plant accepted')
def diff(extra=False):
 expected={p.relative_to(B) for root in ['Aeneas','AeneasMeta'] for p in (B/root).rglob('*') if p.is_file()}
 expected|={p.relative_to(B) for p in B.iterdir() if p.is_file() and (p.suffix=='.lean' or p.name in ['lean-toolchain','lake-manifest.json'])}
 assert expected=={p.relative_to(L) for p in L.rglob('*') if p.is_file()}
 for p in L.rglob('*'):
  if not p.is_file():continue
  rel=p.relative_to(L);old=(B/rel).read_bytes();new=p.read_bytes()
  if str(rel)=='Aeneas/Data/Discriminant.lean':
   old=old.replace(b'public instance $binders:bracketedBinder* :',b'public instance $(mkIdent (Name.mkStr declName "instDiscriminant")):ident $binders:bracketedBinder* :')
  if extra and p.name=='Aeneas.lean':new+=b'\n-- planted second edit\n'
  assert old==new,str(rel)
if sys.argv[1]=='diff':
 plant('G-diff',lambda:diff(True));diff();print('G-diff real PASS')
elif sys.argv[1]=='inventory':
 failures=[]
 def read(p):
  rows=[json.loads(x) for x in re.findall(r'X20JSON (.*)',p.read_text())];assert rows
  return {r['name']:r['type'] for r in rows}
 for prog,ns in [('verifier','AspisX1'),('pool','AspisX2')]:
  a=read(D/f'audit4/{prog}-old.jsonl');b=read(D/f'audit4/{prog}-new.jsonl')
  def check(a,b):
   removed=set(a)-set(b);added=set(b)-set(a);mapping=[]
   for old in sorted(removed):
    assert old.split('.')[-1].startswith('instDiscriminant'),old
    matches=[n for n in added if n.endswith('.instDiscriminant') and b[n]==a[old]]
    assert len(matches)==1,(old,matches)
    new=matches[0];added.remove(new);mapping.append((old,new,a[old]))
   assert not added,added
   for n in set(a)&set(b):assert a[n]==b[n],(n,a[n],b[n])
   return mapping
  # Isolate plants from the known real auxiliary-name violation.
  oi=next(n for n in sorted(set(a)-set(b)) if n.split('.')[-1].startswith('instDiscriminant') and ns+'.' in a[n])
  ni=next(n for n in b if n.endswith('.instDiscriminant') and b[n]==a[oi])
  helper=next(n for n in a if n.startswith(ns+'.') and n.endswith('.read_discriminant') and a[n]==b.get(n))
  fa={oi:a[oi],helper:a[helper]};fb={ni:a[oi],helper:a[helper]}
  x=dict(fb);x['x20_planted_extra']='Nat';plant('G-inventory '+prog+' fixture extra',lambda:check(fa,x))
  x=dict(fb);del x[helper];plant('G-inventory '+prog+' fixture missing',lambda:check(fa,x))
  check(fa,fb);print('G-inventory',prog,'two-declaration positive fixture PASS',flush=True)
  try: mapping=check(a,b)
  except AssertionError as e:
   print('G-inventory',prog,'real FAIL:',str(e),flush=True);failures.append(prog);continue
  with (D/f'renamed-{prog}.tsv').open('w') as f:
   writer=csv.writer(f,delimiter='\t');writer.writerow(['old','new','type'])
   for row in mapping:writer.writerow(row)
  with (D/f'read-discriminant-{prog}.tsv').open('w') as f:
   writer=csv.writer(f,delimiter='\t');writer.writerow(['name','old_type','new_type'])
   for n in sorted(a):
    if n.endswith('.read_discriminant'):
     assert a[n]==b[n];writer.writerow([n,a[n],b[n]])
  print('G-inventory',prog,'PASS',len(a),len(b),'renamed',len(mapping))
  (D/f'audit/{prog}-old.json').write_text(json.dumps(a,sort_keys=True))
  (D/f'audit/{prog}-new.json').write_text(json.dumps(b,sort_keys=True))
 if failures: raise SystemExit(1)
elif sys.argv[1]=='elab':
 rows=[json.loads(x) for x in (D/'exits.jsonl').read_text().splitlines()]
 def check(rs):
  assert all(r['exit']==0 and r['errors']==0 for r in rs)
 real=[r for r in rows if r['label'].startswith(('lib-','verifier-','pool-','joint-')) and r['expect']==0]
 x=copy.deepcopy(real);x[0]['errors']=1;plant('G-elab error',lambda:check(x));x=copy.deepcopy(real);x[0]['exit']=1;plant('G-elab exit',lambda:check(x));check(real);print('G-elab real PASS',len(real),'module runs')
