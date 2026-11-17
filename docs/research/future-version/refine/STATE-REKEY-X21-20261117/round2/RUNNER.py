from pathlib import Path
import os,json,hashlib,subprocess,time,shlex,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');S=W/'state-rekey';D=S/'round2';A=W/'p0/rekey';P=json.load(open(D/'PLAN.json'));out=S/'objs-x21';T='/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean';status='Status: target not yet established'
lock=(S/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):
 p=D/n;q=p.with_name(p.name+'.new');q.write_text(json.dumps(v,indent=2)+'\n');q.replace(p)
lp=str(out)+':'+str(A/'objs-x21')+':'+(S/'lean_path_pool_bind.txt').read_text().strip()
def guard(path):
 assert 'rebuild-x20' not in path.lower() and '/x20/joint/' not in path and '/x6/' not in path
 assert path.split(':')[:3]==[str(out),str(A/'objs-x21'),str(W/'x21env/joint/out')]
try:guard(lp+':'+str(W/'p0/REBUILD-X20/out'));raise RuntimeError('plant failed')
except AssertionError:pass
guard(lp)
assert sha(S/'lean_path_pool_bind.txt')=='f622813c50e1b0cbf0055854cd0ef93a2f3619084e0254638e54e0672a905a5d'
root=P['root'];src=D/(root+'.lean');assert sha(src)==P['modules'][root]['source_sha256'];dest=out/(root+'.olean');assert not dest.exists()
verified={}
for m,r in P['modules'].items():
 if m==root:continue
 obj=W/r['overlay']/'objs-x21'/(m.replace('.','/')+'.olean');assert sha(obj)==r['object_sha256'],m
 # Reject a stale STATE object shadowing any Stream A dependency.
 if r['overlay']=='p0/rekey':assert not (out/(m.replace('.','/')+'.olean')).exists(),m
 verified[str(obj)]=sha(obj)
sealed=json.load(open(D/'SEALED-EXPECTED.json'))
for p,h in sealed.items():assert sha(W/'x21env/joint/out'/p)==h
save('PREFLIGHT.json',{'status':status,'LEAN_PATH':lp,'revision':P['revision'],'source_sha256':sha(src),'verified_dependency_objects':verified,'planted_stale_path_rejected':True,'sealed_programs':sealed})
audit=D/'Audit.lean';audit.write_text('import '+root+'\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for (n, ci) in env.constants.toList do\n    let owner := match env.getModuleIdxFor? n with\n      | some idx => env.header.moduleNames[idx.toNat]!.toString\n      | none => "CURRENT"\n    if owner == '+json.dumps(root)+' then\n      match ci with\n      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>\n        elabCommand (← `(command| #print axioms $(mkIdent n)))\n      | _ => pure ()\n')
cmd=[T,'-j1','-M7000','-DElab.async=false','-R',str(D),'-o',str(dest),str(src)];acmd=[T,'-j1','-M7000','-DElab.async=false',str(audit)]
wrapper=D/'run.sh';wrapper.write_text('#!/bin/bash\n'+shlex.join(cmd)+' > '+str(D/'compile.log')+' 2>&1\nrc=$?\necho "$rc" > '+str(D/'compile.exit')+'\nif [ "$rc" != 0 ]; then exit "$rc"; fi\n'+shlex.join(acmd)+' > '+str(D/'axioms.log')+' 2>&1\nrc=$?\necho "$rc" > '+str(D/'axioms.exit')+'\nexit "$rc"\n')
assert not (W/'p0/HOLD').exists();attempt=f'STATEREKEY-r2-TerminalBounds9-{time.time_ns()}';scope=['bash',str(W/'fv_slot.sh'),attempt,'600','bash',str(wrapper)]
rc=subprocess.call(scope,env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp})
r={'status':status,'module':root,'source_revision':P['revision'],'source_sha256':sha(src),'LEAN_PATH':lp,'attempt':attempt,'command':cmd,'axioms_command':acmd,'scope_command':scope,'exit':rc,'result':'PASSED' if rc==0 else 'FAILED','receipt':{p.name:p.read_text() for p in (W/'receipts'/attempt).iterdir() if p.is_file()},'compile_log':(D/'compile.log').read_text(),'axioms_log':(D/'axioms.log').read_text() if (D/'axioms.log').exists() else ''}
if rc==0:r['object_sha256']=sha(dest)
else:
 q=D/'quarantine';q.mkdir(exist_ok=True)
 for p in out.glob(root+'.*'):p.rename(q/p.name)
save('COMPILES.json',[r]);assert rc==0,'stop; inspect failure'
assert all(sha(Path(p))==h for p,h in verified.items());assert all(sha(W/'x21env/joint/out'/p)==h for p,h in sealed.items())
save('FINAL.json',{'status':status,'LEAN_PATH':lp,'passed':[root],'failed':[],'blocked':[],'STATE_importers':P['STATE_importers'],'source_sha256':sha(src),'object_sha256':sha(dest),'dependencies_and_sealed_programs_unchanged':True})
print(attempt,rc,flush=True)
