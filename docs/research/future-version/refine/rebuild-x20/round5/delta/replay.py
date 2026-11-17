#!/usr/bin/env python3
from pathlib import Path
import os,time,json,hashlib,subprocess
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round5';P=D/'delta';T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
base=json.loads((D/'plan.json').read_text());plan=json.loads((P/'plan.json').read_text());expected=sum(map(len,base['orders'].values()))
while True:
 rows=json.loads((D/'results.json').read_text())['results']
 if len(rows)==expected:break
 print('WAIT_BASE',len(rows),expected,flush=True);time.sleep(60)
done={r['universe']+':'+r['module']:r for r in rows};results=[]
for uid in plan['delta_order']:
 r=dict(plan['nodes'][uid]);u,m=uid.split(':',1);lp=(D/u/('lean_path_'+r['class']+'.txt')).read_text().strip();src=P/'src'/u/(m.replace('.','/')+'.lean');out=D/u/'out'/(m.replace('.','/')+'.olean');assert not out.exists() and not out.is_symlink(),str(out)
 assert hashlib.sha256(src.read_bytes()).hexdigest()==r['source_sha256']
 r.update(source_revision=plan['revision'],LEAN_PATH=lp,source=str(src),output=str(out))
 bad=[dep for dep in r['imports'] if u+':'+dep in plan['nodes'] and done.get(u+':'+dep,{}).get('status') not in ['pass','reused']]
 if bad:r.update(status='blocked',blocked_by=bad)
 else:
  while (W/'p0/HOLD').exists():print('HOLD',uid,flush=True);time.sleep(180)
  attempt='REBUILD-X20-R5-delta-'+m.replace('.','_')+'-'+str(time.time_ns());out.parent.mkdir(parents=True,exist_ok=True);cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(P/'src'/u),'-o',str(out),str(src)]
  r.update(attempt=attempt,command=cmd,hold_checked_absent_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()));print('START',uid,flush=True)
  rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'600',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});receipt=W/'receipts'/attempt
  r.update(exit=rc,status='pass' if rc==0 else 'failed',receipt={p.name:p.read_text() for p in receipt.iterdir() if p.is_file()})
  if rc==0:r['object_sha256']=hashlib.sha256(out.read_bytes()).hexdigest()
  else:print('FAILURE',uid,r['receipt'].get('stdout.log',''),r['receipt'].get('stderr.log',''),flush=True)
  print('END',uid,rc,flush=True)
 done[uid]=r;results.append(r);q=P/'results.json.new';q.write_text(json.dumps(dict(revision=plan['revision'],results=results),indent=2)+'\n');q.replace(P/'results.json')
print('DONE',len(results),flush=True)
