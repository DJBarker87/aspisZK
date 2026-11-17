from pathlib import Path
import json,hashlib,subprocess,time
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rebuild-x20/round7';P=D.parent/'round6'
plan=json.loads((D/'plan.json').read_text());old=json.loads((P/'plan.json').read_text());rows=json.loads((D/'results.json').read_text())['results'];done={r['universe']+':'+r['module']:r for r in rows};accepted=':'.join(p for p in (W/'x20/joint-lean-path.txt').read_text().strip().split(':') if Path(p).exists())
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
roots=set();checks=[]
for u in plan['orders']:
 roots|={D/u/'out',D/u/'src',P/u/'out'}
roots|={Path(p) for p in accepted.split(':')}
scans=[dict(root=str(p),symlinks=subprocess.check_output(['find',str(p),'-type','l'],text=True).splitlines()) for p in sorted(roots)];assert not any(r['symlinks'] for r in scans)
for r in rows:
 uid=r['universe']+':'+r['module'];assert r['key']==plan['nodes'][uid]['key']
 source=D/r['universe']/'src'/(r['module'].replace('.','/')+'.lean')
 assert sha(source)==plan['nodes'][uid]['source_sha256'],(uid,'source hash')
 if r['status'] not in ['pass','reused']:continue
 obj=Path(r['output']);assert sha(obj)==r['object_sha256'],uid
 u=r['universe'];lp=[D/u/'out',P/u/'out']+[Path(p) for p in accepted.split(':')]
 resolved=next(p/(r['module'].replace('.','/')+'.olean') for p in lp if (p/(r['module'].replace('.','/')+'.olean')).exists());assert sha(resolved)==r['object_sha256'],uid
 for dep in r['imports']:
  k=u+':'+dep
  if k not in done:continue
  dr=done[k];assert dr['status'] in ['pass','reused'],(uid,k)
  f=next(p/(dep.replace('.','/')+'.olean') for p in lp if (p/(dep.replace('.','/')+'.olean')).exists());assert sha(f)==dr['object_sha256'],(uid,k,str(f))
 checks.append(dict(context=uid,output=str(obj),object_sha256=r['object_sha256'],resolved=str(resolved),all_dependency_hashes_match=True,reused=uid in old['nodes']))
emissions=[]
for program,mod,filename,expected in [('verifier','AspisX1','Funs','7f1be3f7d253e6aadbc02e4716d33259daa288e91bab61327dff507911f662b3'),('verifier','AspisX1','Types','83070ddae5aa244752ff2f7a6ef7f63d4d06980fd42a981bd5cf6b7c958edd40'),('pool','AspisX2','Funs','af38ecb89e35009ed2d72dae89ecabb7a24b768128e571fb6b45a6bee78e2e13'),('pool','AspisX2','Types','dee7b939cd6ed0ec5afca935596b143f04f25db75cc5cbed78796c34aef68d35')]:
 p=W/'x7/runs/cand-ad4956469732'/program/'aeneas/raw'/mod/(filename+'.lean');actual=sha(p);assert actual==expected;emissions.append(dict(path=str(p),sha256=actual,match=True))
paths=[dict(path=str(p),content=p.read_text(),sha256=sha(p)) for p in [D.parent/name for name in ['lean_path_verifier_bind.txt','lean_path_pool_bind.txt','lean_path_joint.txt']]]
result=dict(utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),revision=plan['revision'],symlink_scans=scans,source_contexts=len(rows),successful_context_hash_checks=len(checks),object_and_dependency_checks=checks,pinned_emissions=emissions,environment_paths=paths,lane_disk_usage=subprocess.check_output(['du','-sh',str(D.parent)],text=True),HOLD_observed=(W/'p0/HOLD').exists(),HOLD_mutated=False)
p=D/'final-state.json';q=p.with_suffix('.json.new');q.write_text(json.dumps(result,indent=2)+'\n');q.replace(p)
print(json.dumps({k:v for k,v in result.items() if k not in ['object_and_dependency_checks','symlink_scans','environment_paths','pinned_emissions']},indent=2))
