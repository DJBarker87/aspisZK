from pathlib import Path
import os,json,hashlib,subprocess,time,shlex,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'state-rekey';A=W/'p0/rekey';P=json.load(open(D/'PLAN.json'));out=D/'objs-x21';T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean'
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(p,v):
 q=p.with_name(p.name+'.new');q.write_text(json.dumps(v,indent=2)+'\n');q.replace(p)
lp=str(out)+':'+str(A/'objs-x21')+':'+(D/'lean_path_pool_bind.txt').read_text().strip()
def pathguard(s):
 assert 'rebuild-x20' not in s.lower() and '/x20/joint/' not in s and '/x6/' not in s
 assert s.split(':')[:3]==[str(out),str(A/'objs-x21'),str(W/'x21env/joint/out')]
plant=False
try:pathguard(lp+':'+str(W/'p0/rebuild-x20/round6/bound/out'))
except AssertionError:plant=True
assert plant;pathguard(lp)
# Verify the Stream A evidence for every reused repository dependency, including source and object hashes.
known={}
for file in ['reuse-manifest.json','r2-reuse.json']:
 data=json.load(open(A/file))
 if isinstance(data,dict):data=list(data.values())
 for r in data:
  if isinstance(r,dict) and 'module' in r:known[r['module']]=r
for file in ['results.json','r2-results.json']:
 for r in json.load(open(A/file)):
  if r.get('status')=='pass':known[r['module']]=r
verified={};missing={}
for m,r in P['modules'].items():
 if m in P['order']:continue
 obj=A/'objs-x21'/(m.replace('.','/')+'.olean')
 if not obj.exists():missing[m]='not admitted in Stream A overlay';continue
 k=known.get(m);assert k is not None,('no evidence',m)
 assert k['source_sha256']==r['source_sha256'],('source mismatch',m)
 h=sha(obj);expected=k.get('object_sha256')
 if expected is None:
  refs=k.get('references',[]);expected=next(x['sha256'] for x in refs if x['destination']==str(obj))
 assert h==expected,('object mismatch',m)
 verified[m]={'source_sha256':r['source_sha256'],'object_sha256':h}
programs={str(p):sha(p) for p in (W/'x21env/joint/out').rglob('*.olean')}
assert not list(out.rglob('*.olean')),'overlay must start empty'
save(D/'PREFLIGHT.json',{'status':'Status: target not yet established','LEAN_PATH':lp,'planted_REBUILD_X20_rejected':plant,'real_path_passed':True,'verified_dependencies':verified,'missing_dependencies':missing,'program_objects':programs})
results=[]
for i,m in enumerate(P['order'],1):
 r={'status':'Status: target not yet established','module':m,'order':i,'source_revision':P['revision'],'source_sha256':P['modules'][m]['source_sha256'],'LEAN_PATH':lp}
 blockers=sorted(set(P['closure'][m])&set(missing))
 blockers+=sorted(x['module'] for x in results if x['result']!='PASSED' and x['module'] in P['closure'][m])
 if blockers:
  r.update(result='BLOCKED',blockers=blockers);results.append(r);save(D/'RESULTS.json',results);print('BLOCKED',m,blockers,flush=True);continue
 assert not (W/'p0/HOLD').exists(),'Stream A HOLD'
 src=D/'src'/(m+'.lean');assert sha(src)==r['source_sha256'];dest=out/(m+'.olean');rd=D/'attempts'/f'{i:02d}';rd.mkdir(parents=True)
 audit=rd/'Audit.lean';audit.write_text('import '+m+'\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for (n, ci) in env.constants.toList do\n    let owner := match env.getModuleIdxFor? n with\n      | some idx => env.header.moduleNames[idx.toNat]!.toString\n      | none => "CURRENT"\n    if owner == '+json.dumps(m)+' then\n      match ci with\n      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>\n        elabCommand (← `(command| #print axioms $(mkIdent n)))\n      | _ => pure ()\n')
 cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(D/'src'),'-o',str(dest),str(src)];acmd=[T,'-j1','-M7000','-DElab.async=false',str(audit)]
 wrapper=rd/'run.sh';wrapper.write_text('#!/bin/bash\n'+shlex.join(cmd)+' > '+str(rd/'compile.log')+' 2>&1\nrc=$?\necho "$rc" > '+str(rd/'compile.exit')+'\nif [ "$rc" != 0 ]; then cat '+str(rd/'compile.log')+'; exit "$rc"; fi\n'+shlex.join(acmd)+' > '+str(rd/'axioms.log')+' 2>&1\nrc=$?\necho "$rc" > '+str(rd/'axioms.exit')+'\ncat '+str(rd/'compile.log')+' '+str(rd/'axioms.log')+'\nexit "$rc"\n')
 attempt=f'STATEREKEY-r1-{i:02d}-{time.time_ns()}';scope=['bash',str(W/'fv_slot.sh'),attempt,'600','bash',str(wrapper)]
 print('START',m,flush=True);rc=subprocess.call(scope,env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp})
 r.update(result='PASSED' if rc==0 else 'FAILED',attempt=attempt,command=cmd,axioms_command=acmd,scope_command=scope,exit=rc,receipt={p.name:p.read_text() for p in (W/'receipts'/attempt).iterdir() if p.is_file()},compile_log=(rd/'compile.log').read_text() if (rd/'compile.log').exists() else '',axioms_log=(rd/'axioms.log').read_text() if (rd/'axioms.log').exists() else '')
 if rc==0:r['object_sha256']=sha(dest)
 elif dest.exists():
  q=D/'quarantine';q.mkdir(exist_ok=True);dest.rename(q/dest.name)
 results.append(r);save(D/'RESULTS.json',results);print('END',m,rc,flush=True)
 if rc in [124,137]:raise RuntimeError('resource review required')
assert all(sha(Path(p))==h for p,h in programs.items())
assert all(sha(A/'objs-x21'/(m.replace('.','/')+'.olean'))==r['object_sha256'] for m,r in verified.items())
for m in missing:assert not (A/'objs-x21'/(m.replace('.','/')+'.olean')).exists()
save(D/'FINAL.json',{'status':'Status: target not yet established','LEAN_PATH':lp,'counts':{s:sum(r['result']==s for r in results) for s in ['PASSED','FAILED','BLOCKED']},'sealed_program_objects_unchanged':True,'stream_a_dependencies_unchanged':True,'blocked_objects_absent':all(not (out/(r['module']+'.olean')).exists() for r in results if r['result']!='PASSED')})
