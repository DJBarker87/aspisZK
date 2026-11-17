#!/usr/bin/env python3
"""Committed revision delta and blocked-context replay, one 8 GiB scope.
Cache reuse uses individual inode references (hard links), never tree copies,
symlinks, scratch candidates, historical lane overlays, or stale-key objects.
"""
from pathlib import Path
import os,json,time,hashlib,subprocess,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');L=W/'p0/rebuild-x20';D=L/'round6';P=L/'round5'
lock=(D/'controller.lock').open('w');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
plan=json.loads((D/'plan.json').read_text());nodes=plan['nodes'];old=json.loads((P/'results.json').read_text())['results']+json.loads((P/'delta/results.json').read_text())['results'];cache={r['key']:r for r in old if r['status'] in ['pass','reused']};results=[];done={}
T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic(p,obj):q=p.with_name(p.name+'.new');q.write_text(json.dumps(obj,indent=2)+'\n');q.replace(p)
def save():atomic(D/'results.json',dict(revision=plan['revision'],results=results))
if (D/'results.json').exists():
 results=json.loads((D/'results.json').read_text())['results'];done={r['universe']+':'+r['module']:r for r in results}
 for r in results:
  if r['status'] in ['pass','reused']:cache[r['key']]=r
accepted=(W/'x20/joint-lean-path.txt').read_text().strip();assert '/p0/' not in accepted and '/x6/' not in accepted
failcache={r['key']:r for r in old if r['status']=='failed' and r['module']!='contracts.CoreArraySliceOps_sliceArrayEq'}
scans=[]
missing_roots=[p for p in accepted.split(':') if not Path(p).exists()]
atomic(D/'absent-unused-package-roots.json',missing_roots)
accepted=':'.join(p for p in accepted.split(':') if Path(p).exists())
for root in accepted.split(':'):
 links=subprocess.check_output(['find',root,'-type','l'],text=True).splitlines();assert not links,(root,links)
 scans.append(dict(root=root,symlinks=links))
atomic(D/'accepted-root-symlink-scan.json',scans)
# Preseed exact recursive-key hits independently, so the changed contract runs first.
for u,order in plan['orders'].items():
 out=D/u/'out';out.mkdir(exist_ok=True)
 for m in order:
  uid=u+':'+m;r=dict(nodes[uid]);dest=out/(m.replace('.','/')+'.olean')
  if uid in done:continue
  if r['key'] in failcache:
   prev=failcache[r['key']];r.update(prev);r['reused_failure_evidence']=True;results.append(r);done[uid]=r;continue
  if r['key'] not in cache:continue
  prev=cache[r['key']];ref=Path(prev['output']);assert ref.is_file()
  assert sha(ref)==prev['object_sha256']
  dest.parent.mkdir(parents=True,exist_ok=True);refs=[]
  for f in sorted(ref.parent.glob(ref.stem+'.olean*')):
   target=dest.with_name(f.name);origin=f.resolve(strict=True)
   assert not target.exists() and not target.is_symlink();os.link(origin,target)
   refs.append(dict(path=str(target),reference=str(origin),sha256=sha(target),same_inode=target.stat().st_ino==origin.stat().st_ino))
  r.update(status='reused',reuse_kind='exact-recursive-key-inode-reference',prior_source_revision=prev.get('source_revision'),output=str(dest),object_sha256=sha(dest),references=refs,source_revision=plan['revision'])
  results.append(r);done[uid]=r
save()
for u,order in plan['orders'].items():
 out=D/u/'out';lp=str(out)+':'+accepted
 for m in order:
  uid=u+':'+m
  if uid in done:continue
  r=dict(nodes[uid]);src=D/u/'src'/(m.replace('.','/')+'.lean');dest=out/(m.replace('.','/')+'.olean');assert sha(src)==r['source_sha256'];r.update(source_revision=plan['revision'],LEAN_PATH=lp,source=str(src),output=str(dest))
  bad=[dep for dep in r['imports'] if u+':'+dep in nodes and done.get(u+':'+dep,{}).get('status') not in ['pass','reused']]
  if bad:r.update(status='blocked',blocked_by=bad)
  else:
   while (W/'p0/HOLD').exists():print('HOLD',uid,flush=True);time.sleep(180)
   assert not subprocess.check_output(['find',str(out),'-type','l'],text=True)
   attempt='REBUILD-X20-R6-'+u+'-'+m.replace('.','_')+'-'+str(time.time_ns());dest.parent.mkdir(parents=True,exist_ok=True)
   cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(D/u/'src'),'-o',str(dest),str(src)]
   r.update(attempt=attempt,command=cmd,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),symlink_scan='accepted-root-symlink-scan.json; per-launch output root scan empty')
   if (W/'p0/HOLD').exists():raise RuntimeError('HOLD appeared before admission')
   print('START',uid,flush=True);rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});receipt=W/'receipts'/attempt
   r.update(exit=rc,status='pass' if rc==0 else 'failed',receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()})
   if rc==0:r['object_sha256']=sha(dest)
   else:print('NONZERO',uid,json.dumps(r['receipt']),flush=True)
   print('END',uid,rc,flush=True)
  results.append(r);done[uid]=r;save()
print('DONE',len(results),flush=True)
