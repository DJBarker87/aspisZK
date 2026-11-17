from pathlib import Path
import json,os,time,subprocess,hashlib,re,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round8'
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
plan=json.loads((D/'plan.json').read_text());T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
base=(D.parent/'lean_path_joint.txt').read_text();assert hashlib.sha256(base.encode()).hexdigest()=='0c3cb8fc804a46aabd20d6bd8881fa543b6df1a33314319c6a0fe7915deba298'
assert all((D.parent/f).read_text()==base for f in ['lean_path_verifier_bind.txt','lean_path_pool_bind.txt'])
(D/'out').mkdir(exist_ok=True);lp=str(D/'out')+':'+base.strip();(D/'lean_path_joint.txt').write_text(lp+'\n')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def axioms(s):
 pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^]]*)\]",s,re.S)
 return {name:sorted(x.strip() for x in values.split(',') if x.strip()) for name,values in pairs}
prior=json.loads((D.parent/'round7/results.json').read_text())['results']; results=[]
for r in plan['modules']:
 m=r['module'];src=D/'src'/(m+'.lean');dest=D/'out'/(m+'.olean');assert sha(src)==r['source_sha256']
 deps=[]
 for dep in r['imports']:
  obj=next((Path(root)/(dep.replace('.','/')+'.olean') for root in lp.split(':') if (Path(root)/(dep.replace('.','/')+'.olean')).exists()),None);assert obj,dep
  prev=next((x for x in results if x['module']==dep),None) or next(x for x in prior if x['universe']=='bound' and x['module']==dep)
  assert sha(obj)==prev['object_sha256'],dep
  deps.append(dict(module=dep,path=str(obj),sha256=sha(obj)))
 for root in [str(D/'src')]+lp.split(':'):
  assert not Path(root).is_symlink(),root
  assert not subprocess.check_output(['find',root,'-type','l'],text=True),root
 while (W/'p0/HOLD').exists():print('HOLD waiting',flush=True);time.sleep(180)
 attempt='REBUILD-X20-R8-'+m+'-'+str(time.time_ns());cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(D/'src'),'-o',str(dest),str(src)]
 row={**r,'source_revision':plan['revision'],'source':str(src),'output':str(dest),'LEAN_PATH':lp,'command':cmd,'attempt':attempt,'resolved_dependencies':deps,'hold_checked_absent_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'symlink_scan':'all source and LEAN_PATH roots empty before launch'}
 assert not (W/'p0/HOLD').exists()
 print('START',m,flush=True)
 rc=subprocess.call(['bash',str(W/'fv_slot.sh'),attempt,'180',*cmd],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp})
 row.update(exit=rc,receipt={p.name:p.read_text() for p in (W/'receipts'/attempt).iterdir() if p.is_file()})
 current=axioms(row['receipt'].get('stdout.log',''));old=axioms(r['landing_stdout']);row.update(current_axioms=current,landing_axioms=old)
 row['axiom_comparison']='PASS' if current==old and len(current)==r['print_count'] and all(set(v)<=set(['propext','Classical.choice','Quot.sound']) for v in current.values()) else 'FAIL'
 if rc==0:row['object_sha256']=sha(dest)
 results.append(row);q=D/'results.json.new';q.write_text(json.dumps(dict(revision=plan['revision'],results=results),indent=2));q.replace(D/'results.json')
 print('END',m,rc,row['axiom_comparison'],flush=True)
 if rc or row['axiom_comparison']!='PASS':
  print(row['receipt'].get('stdout.log',''),row['receipt'].get('stderr.log',''),flush=True);raise SystemExit(rc or 1)
print('GATE: APPROVED at',plan['revision'],flush=True)
