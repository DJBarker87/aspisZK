from pathlib import Path
import json,os,time,subprocess,hashlib,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round7';lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX)
old=json.loads((D.parent/'round6/plan.json').read_text());final=json.loads((D/'plan.json').read_text());data=json.loads((D.parent/'round6/results.json').read_text());rows=data['results'];assert len(rows)==sum(map(len,old['orders'].values()))
q=D/'initial-results.json.new';q.write_text(json.dumps(data));q.replace(D/'initial-results.json');q=D/'initial-plan.json.new';q.write_text(json.dumps(old));q.replace(D/'initial-plan.json')
done={r['universe']+':'+r['module']:r for r in rows};accepted=':'.join(p for p in (W/'x20/joint-lean-path.txt').read_text().strip().split(':') if Path(p).exists());T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
for uid,r in final['nodes'].items():
 if uid in old['nodes']:assert r['key']==old['nodes'][uid]['key'],uid
excluded=['AspisRefineEnv','BindImpactAudit','P0EnvAudit','AspisR33ConstantWalk']
for u in final['orders']:(D/u/'out').mkdir(parents=True,exist_ok=True)
lp=str(D/'bound/out')+':'+str(D.parent/'round6/bound/out')+':'+accepted
paths=[]
for filename in ['lean_path_verifier_bind.txt','lean_path_pool_bind.txt','lean_path_joint.txt']:
 p=D.parent/filename
 if p.exists():
  q=D.parent/'quarantine'/(filename+'.before-round7-'+str(time.time_ns()));p.rename(q)
 q=p.with_suffix('.txt.new');q.write_text(lp+'\n');q.replace(p)
 paths.append(dict(path=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),content=p.read_text()))
(D/'environment-paths.json').write_text(json.dumps(paths,indent=2))
for r in rows:
 if r['status'] in ['pass','reused']:
  p=Path(r['output']);assert hashlib.sha256(p.read_bytes()).hexdigest()==r['object_sha256'],r['module']
(D/'reuse-validation.json').write_text(json.dumps(dict(prior_revision=old['revision'],unchanged_recursive_keys=len(old['nodes']),all_object_hashes_match=True,excluded_tooling=excluded),indent=2))
for u,order in final['orders'].items():
 for m in order:
  uid=u+':'+m
  if uid in done:continue
  r=dict(final['nodes'][uid]);out=D/u/'out';dest=out/(m.replace('.','/')+'.olean');src=D/u/'src'/(m.replace('.','/')+'.lean');lp=str(out)+':'+str(D.parent/'round6'/u/'out')+':'+accepted;assert hashlib.sha256(src.read_bytes()).hexdigest()==r['source_sha256'];r.update(source_revision=final['revision'],LEAN_PATH=lp,source=str(src),output=str(dest))
  bad=[dep for dep in r['imports'] if u+':'+dep in final['nodes'] and done.get(u+':'+dep,{}).get('status') not in ['pass','reused']]
  if bad:r.update(status='blocked',blocked_by=bad)
  else:
   while (W/'p0/HOLD').exists():print('HOLD',uid,flush=True);time.sleep(180)
   for root in lp.split(':'):assert not subprocess.check_output(['find',root,'-type','l'],text=True)
   dest.parent.mkdir(parents=True,exist_ok=True);attempt='REBUILD-X20-R7-delta-'+m+'-'+str(time.time_ns());cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(D/u/'src'),'-o',str(dest),str(src)];r.update(attempt=attempt,command=cmd,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),symlink_scan='all LEAN_PATH roots empty before launch')
   if (W/'p0/HOLD').exists():raise RuntimeError('HOLD appeared before admission')
   print('START',uid,flush=True);rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});receipt=W/'receipts'/attempt;r.update(exit=rc,status='pass' if rc==0 else 'failed',receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()})
   if rc==0:r['object_sha256']=hashlib.sha256(dest.read_bytes()).hexdigest()
   else:print('NONZERO',uid,json.dumps(r['receipt']),flush=True)
   print('END',uid,rc,flush=True)
  rows.append(r);done[uid]=r;q=D/'results.json.new';q.write_text(json.dumps(dict(revision=final['revision'],results=rows),indent=2));q.replace(D/'results.json')
q=D/'plan.json.new';q.write_text(json.dumps(final));q.replace(D/'plan.json');print('DONE',len(rows),flush=True)
