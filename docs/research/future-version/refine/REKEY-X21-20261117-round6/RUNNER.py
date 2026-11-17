from pathlib import Path
import os,subprocess,json,hashlib,time,re,fcntl
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rekey';T=Path('/home/dombarker/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean');P=json.load(open(D/'r6-plan.json'));out=D/'objs-x21';audit=D/'audit';audit.mkdir(exist_ok=True);Q=D/'quarantine';Q.mkdir(exist_ok=True)
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def atomic(p,j):q=p.with_name(p.name+'.new');q.write_text(json.dumps(j,indent=2)+'\n');q.replace(p)
reuse=json.load(open(D/"r2-reuse.json"))
base=(D/'lean_path_joint.txt').read_text().strip();lp=str(W/'state-rekey/objs-x21')+':'+str(out)+':'+base
assert '/x21env/joint/out:' in lp
for bad in ['/p0/rebuild-x20/','/x20/joint/out','/x6/objs','/p0/bind/objs','/p0/env/objs','/x3/aeneas-src/backends/lean/.lake/build/']:assert bad not in lp
results=[]
order=json.load(open(D/'r6-plan.json'))['order']
for i,m in enumerate(order,1):
 while (W/'p0/HOLD').exists():print('HOLD',m,flush=True);time.sleep(180)
 r=P['modules'][m];src=D/'src'/(m.replace('.','/')+'.lean');assert sha(src)==r['source_sha256'];dest=out/(m.replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
 # Retain previous outputs in unique quarantine before replacement.
 old=Q/('r6-previous-'+str(i)+'-'+str(time.time_ns()));old.mkdir()
 for f in dest.parent.glob(dest.name+'*'):f.rename(old/f.name)
 # Each successful module is audited through actual #print axioms commands for all owned definitions/theorems.
 af=audit/(str(i)+'.lean');af.write_text('import '+m+'\nimport Lean\nopen Lean Elab Command\nrun_cmd do\n  let env ← getEnv\n  for (n, ci) in env.constants.toList do\n    let owner := match env.getModuleIdxFor? n with\n      | some idx => env.header.moduleNames[idx.toNat]!.toString\n      | none => "CURRENT"\n    if owner == '+json.dumps(m)+' then\n      match ci with\n      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>\n        elabCommand (← `(command| #print axioms $(mkIdent n)))\n      | _ => pure ()\n')
 attempt=f'REKEY-X21-r6-{i:03d}-{time.time_ns()}';rd=D/'r6-module-receipts'/f'{i:03d}';rd.mkdir(parents=True)
 cmd=[str(T),'-j1','-M7000','-DElab.async=false','-R',str(D/'src'),'-o',str(dest),str(src)];acmd=[str(T),'-j1','-M7000','-DElab.async=false',str(af)]
 wrapper=rd/'run.sh';import shlex
 wrapper.write_text('#!/bin/bash\n'+shlex.join(cmd)+' > '+shlex.quote(str(rd/'compile.log'))+' 2>&1\nrc=$?\necho "$rc" > '+str(rd/'compile.exit')+'\nif [ "$rc" != 0 ]; then cat '+str(rd/'compile.log')+'; exit "$rc"; fi\n'+shlex.join(acmd)+' > '+str(rd/'axioms.log')+' 2>&1\nrc=$?\necho "$rc" > '+str(rd/'axioms.exit')+'\ncat '+str(rd/'compile.log')+' '+str(rd/'axioms.log')+'\nexit "$rc"\n')
 r={**r,'module':m,'order':i,'attempt':attempt,'source_revision':P['revision'],'LEAN_PATH':lp,'command':cmd,'axioms_command':acmd,'scope_command':['bash',str(W/'fv_slot.sh'),attempt,'600','bash',str(wrapper)],'hold_checked_absent_utc':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())}
 assert not (W/'p0/HOLD').exists();print('START',i,m,flush=True)
 rc=subprocess.call(r['scope_command'],env={**os.environ,'FV_CAP_G':'8','LEAN_PATH':lp});receipt=W/'receipts'/attempt
 r.update(exit=rc,receipt={f.name:f.read_text() for f in receipt.iterdir() if f.is_file()},compile_log=(rd/'compile.log').read_text() if (rd/'compile.log').exists() else '',axioms_log=(rd/'axioms.log').read_text() if (rd/'axioms.log').exists() else '',compile_exit=int((rd/'compile.exit').read_text()) if (rd/'compile.exit').exists() else None)
 r['status']='pass' if rc==0 else 'failed';r['first_error']=next((l for l in (r['compile_log']+'\n'+r['axioms_log']).splitlines() if 'error:' in l),None)
 if rc==0:r['object_sha256']=sha(dest)
 else:
  for f in dest.parent.glob(dest.name+'*'):
   q=Q/f'{i:03d}';q.mkdir(exist_ok=True);f.rename(q/f.name)
 results.append(r);atomic(D/'r6-results.json',results);print('END',i,m,rc,r['first_error'],flush=True)
 if rc != 0 or rc in [124,137] or 'oom_kill 1' in r['receipt'].get('memory_events',''):print('MANDATORY REVIEW',flush=True);break
atomic(D/'r6-complete.json',dict(count=len(results),expected=len(order),finished_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime())))
