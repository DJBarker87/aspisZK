#!/usr/bin/env python3
"""Round 5: sequential, committed-byte replay; never adapts a proof/source.
Fresh complete roots; only committed-source/Aeneas-free x6 references and exact
recursive-key reuse of this replay's fresh outputs. No old lane fallback.
"""
from pathlib import Path
import os,subprocess,json,hashlib,time
W=Path('/home/dombarker/project-offloads/future-version-20261111')
D=W/'p0/rebuild-x20/round5'
T=Path('/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean')
plan=json.loads((D/'plan.json').read_text());nodes=plan['nodes'];results=[];done={};keys={}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic(p,value):
 q=p.with_name(p.name+'.new');q.write_text(json.dumps(value,indent=2)+'\n');q.replace(p)
def save():atomic(D/'results.json',dict(revision=plan['revision'],results=results))
if (D/'results.json').exists():
 results=json.loads((D/'results.json').read_text())['results']
 for row in results:
  uid=row['universe']+':'+row['module'];assert uid in nodes and row['key']==nodes[uid]['key']
  done[uid]=row
  if row['status'] in ['pass','reused']:keys.setdefault(row['key'],row)
# Immutable accepted X20 packaged universe, with no old p0 or x6 path.
accepted=(W/'x20/joint-lean-path.txt').read_text().strip()
assert all('/p0/' not in p and '/x6/' not in p for p in accepted.split(':'))
for universe in plan['orders']:
 out=D/universe/'out';out.mkdir(exist_ok=True)
 lp=str(out)+':'+accepted
 for cls in ['verifier','pool','joint','model']:
  p=D/universe/('lean_path_'+cls+'.txt');q=p.with_suffix('.txt.new');q.write_text(lp+'\n');q.replace(p)
 for m in plan['orders'][universe]:
  uid=universe+':'+m
  if uid in done:continue
  r=dict(nodes[uid]);src=D/universe/'src'/(m.replace('.','/')+'.lean');dest=out/(m.replace('.','/')+'.olean')
  assert sha(src)==r['source_sha256'],uid
  r.update(LEAN_PATH=lp,source_revision=plan['revision'],source=str(src),output=str(dest))
  bad=[dep for dep in r['imports'] if universe+':'+dep in nodes and done.get(universe+':'+dep,{}).get('status') not in ['pass','reused']]
  if bad:
   r.update(status='blocked',blocked_by=bad);done[uid]=r;results.append(r);save();continue
  dest.parent.mkdir(parents=True,exist_ok=True)
  ref=None
  if r['reuse_x6_aeneas_free']:ref=W/'x6/objs'/(m.replace('.','/')+'.olean');kind='committed-x6-aeneas-free'
  elif r['key'] in keys:ref=Path(keys[r['key']]['output']);kind='fresh-identical-recursive-key'
  if ref:
   assert ref.is_file(),str(ref)
   links=[]
   for f in sorted(ref.parent.glob(ref.stem+'.olean*')):
    target=dest.with_name(f.name);assert not target.exists() and not target.is_symlink(),str(target)
    target.symlink_to(f);links.append(dict(path=str(target),reference=str(f),sha256=sha(f)))
   r.update(status='reused',reuse_kind=kind,references=links,object_sha256=sha(dest));keys.setdefault(r['key'],r)
  else:
   while (W/'p0/HOLD').exists():
    print('HOLD',uid,time.time(),flush=True);time.sleep(180)
   attempt='REBUILD-X20-R5-'+universe+'-'+m.replace('.','_')+'-'+str(time.time_ns())
   cmd=[str(T),'-j1','-M7000','-DElab.async=false','-R',str(D/universe/'src'),'-o',str(dest),str(src)]
   if m in ['AspisR33ConstantWalk','AspisGeomRound8Audit','P0EnvAudit']:
    cmd=['python3','-I',str(D/'confine-writes.py'),str(D),*cmd]
    r['filesystem_write_confinement']=str(D)
   # HOLD is tested immediately before each fv_slot admission request.
   if (W/'p0/HOLD').exists():raise RuntimeError('HOLD appeared before launch; checkpoint retained')
   r.update(attempt=attempt,command=cmd,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
   print('START',uid,attempt,flush=True)
   start=time.monotonic()
   rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'LEAN_PATH':lp,'FV_CAP_G':'8'})
   receipt=W/'receipts'/attempt
   r.update(exit=rc,elapsed_driver_s=time.monotonic()-start,status='pass' if rc==0 else 'failed',receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()})
   if rc==0:
    r['object_sha256']=sha(dest);keys[r['key']]=r
   else:
    print('FAILURE',uid,r['receipt'].get('stdout.log',''),r['receipt'].get('stderr.log',''),flush=True)
   print('END',uid,rc,flush=True)
  done[uid]=r;results.append(r);save()
 print('UNIVERSE_DONE',universe,flush=True)
print('DONE',len(results),flush=True)
