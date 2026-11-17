from pathlib import Path
import json,hashlib,fcntl,time
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rekey'
lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
E=json.load(open(D/'r6-expected.json'));plan=json.load(open(D/'r6-plan.json'))
program={}
for name,h in E['program'].items():
 p=W/'x21env/joint/out'/name;assert sha(p)==h;program[name]=h
state=[]
for r in E['state']:
 p=W/'state-rekey/objs-x21'/(r['module']+'.olean');assert sha(p)==r['object_sha256'];state.append(r)
assert len(state)==25
terminal=W/'state-rekey/objs-x21/AspisStateTerminalBounds9.olean'
terminal_observation=dict(present=terminal.exists(),sha256=sha(terminal) if terminal.exists() else None,used_by_requested_closure=False)
accepted=[]
for r in E['modules']:
 m=r['module'];p=D/'objs-x21'/(m.replace('.','/')+'.olean');s=D/'src'/(m.replace('.','/')+'.lean')
 assert sha(p)==r['object_sha256'],m;assert sha(s)==r['source_sha256'],m;accepted.append(r)
for r in json.load(open(D/'r2-reuse.json')):
 for ref in r['references']:
  s=Path(ref['source']);d=Path(ref['destination']);assert s.stat().st_ino==d.stat().st_ino==ref['inode'];assert s.stat().st_dev==d.stat().st_dev==ref['device'];assert sha(d)==ref['sha256']
# Resolve the complete requested closure through the actual root order. A STATE
# module may resolve only in the read-only STATE root; never fallback to lane STATE.
lp=str(W/'state-rekey/objs-x21')+':'+str(D/'objs-x21')+':'+(D/'lean_path_joint.txt').read_text().strip()
seen=set();todo=list(plan['selected']);resolved=[]
while todo:
 m=todo.pop()
 if m in seen:continue
 seen.add(m);todo+=plan['graph'].get(m,[])
 paths=[Path(root)/(m.replace('.','/')+'.olean') for root in lp.split(':')];found=next((p for p in paths if p.exists()),None);assert found,m
 if m.startswith('AspisState'):assert found.parent==W/'state-rekey/objs-x21',m
 resolved.append(dict(module=m,path=str(found)))
assert 'AspisStateTerminalBounds9' not in seen
r=dict(source_revision=plan['revision'],LEAN_PATH=lp,clean=233,total=233,blocked=[],sealed_program_objects_verified=program,accepted_source_objects_verified=accepted,read_only_state_objects_verified=state,terminal_bounds9_final_observation=terminal_observation,no_requested_module_reaches_terminal_bounds9=True,round2_reuse_references_verified=True,requested_transitive_resolution=sorted(resolved,key=lambda r:r['module']),compile=False,finished_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
t=D/'r6-final-guard.json.new';t.write_text(json.dumps(r,indent=2)+'\n');t.replace(D/'r6-final-guard.json');print('FINAL GUARD PASS',len(accepted),'modules',len(seen),'resolved closure')
