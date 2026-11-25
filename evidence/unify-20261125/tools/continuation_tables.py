#!/usr/bin/env python3
"""Consolidate ruled repairs, static candidate outcomes and landing actions."""
import collections,csv,hashlib,io,pathlib,subprocess
e=pathlib.Path('evidence/unify-20261125')
def read(name):return list(csv.DictReader((e/name).open(),delimiter='\t'))
def write(name,rows,fields):
 with (e/name).open('w') as f:
  w=csv.DictWriter(f,fields,delimiter='\t',lineterminator='\n');w.writeheader();w.writerows(rows)
manifest={r['module']:r for r in read('MANIFEST.tsv')};ledger=read('LEDGER.tsv');latest={r['target']:r for r in ledger}
state={m:('compiled' if latest[m]['exit']=='0' else 'failed') for m in manifest if m in latest and latest[m]['source_sha256']==manifest[m]['sha256']}
while True:
 new={m:'blocked' for m,r in manifest.items() if m not in state and any(state.get(d) in ('failed','blocked') for d in r['imports'].split(','))}
 if not new:break
 state.update(new)
repairs=read('UNIFY-REPAIRS.tsv')
for r in repairs:
 if r['module'] in state:r['status']=state[r['module']]
write('UNIFY-REPAIRS.tsv',repairs,list(repairs[0]) if repairs else ['module','kind','old_sha256','new_sha256','commit'])
reverse=collections.defaultdict(set)
for m,r in manifest.items():
 for d in r['imports'].split(','):reverse[d].add(m)
def dependants(m):
 seen={m};todo=[m]
 while todo:
  for d in reverse[todo.pop()]-seen:seen.add(d);todo.append(d)
 return seen
candidates=sorted({r['module'] for r in read('UNIFY-DIFF.tsv') if r['fork_candidate']=='true'})
out=[]
for m in candidates:
 deps=dependants(m);rr=sorted({r['module'] for r in repairs if r['module'] in deps});bad=sorted(x for x in deps if state.get(x)=='failed');pending=sorted(x for x in deps if state.get(x) not in ('compiled','failed'))
 status='dropped from unified closure; no compile required' if m not in manifest else ('fork' if bad else ('pending dependant outcome' if pending else ('needed a repair' if rr else 'compiled and every dependant compiled unchanged')))
 out.append(dict(module=m,status=status,repairs=','.join(rr),failed_dependants=','.join(bad),uncompiled_dependants=len(pending) if m in manifest else 0,dependants_including_self=len(deps) if m in manifest else 0))
write('STATIC-STATUS.tsv',out,['module','status','repairs','failed_dependants','uncompiled_dependants','dependants_including_self'])
forks=read('FORKS.tsv');by_static={r['module']:r for r in out}
for r in forks:
 if r['status'].startswith(('FORK CANDIDATE','STATIC CANDIDATE')):
  v=by_static[r['module']];r['status']='STATIC CANDIDATE; '+v['status']+'; repairs='+v['repairs']+'; failed='+v['failed_dependants']
 elif r['module'] in ('ProverAspis.Funs','R1Line18Geometry','TraceReadDecomposeP') and state.get(r['module'])=='compiled':
  r['status']='RESOLVED by U1 matched runner' if r['module']!='TraceReadDecomposeP' else 'RESOLVED by U2 fixture extension; no theorem statement changed'
write('FORKS.tsv',forks,list(forks[0]))
updates=[]
for r in repairs:
 if r.get('status')=='compiled':
  m=r['module'];updates.append(dict(module=m,source_path=manifest[m]['source_path'],commit=r['commit'],sha256=r['new_sha256'],action='replace',reason=r['kind'],declaration='-'))
pool={}
for name in ['MANIFEST.tsv','DROPPED.tsv']:
 text=subprocess.check_output(['git','show','a0c636c2ff1:'+str(e/name)],text=True)
 for r in csv.DictReader(io.StringIO(text),delimiter='\t'):pool[r['module']]=r
fields=['module','rule','source_path','commit','sha256','reason']
dropped=[{k:r.get(k,'not reached by selected union import closure' if k=='reason' else '') for k in fields} for m,r in sorted(pool.items()) if m not in manifest]
write('DROPPED.tsv',dropped,fields)
for r in dropped:
 updates.append({k:r[k] for k in ['module','source_path','commit','sha256']}|dict(action='drop from unified privacy closure',reason=r['reason']+'; selection owner to confirm global retention',declaration='-'))
for r in forks:
 if r['status'].startswith('FORK;'):
  m=r['module'];s=manifest[m];updates.append({k:s[k] for k in ['module','source_path','commit','sha256']}|dict(action='fork; LEAD TO CONFIRM',reason=r['status'],declaration=r['declaration']))
write('SELECTION-UPDATES.tsv',updates,['module','source_path','commit','sha256','action','reason','declaration'])
print('states',dict(collections.Counter(state.values())),'pending',len(manifest)-len(state),'static',dict(collections.Counter(r['status'] for r in out)),'landing actions',len(updates))
