from pathlib import Path
import hashlib,json,fcntl,time
W=Path('/home/dombarker/project-offloads/future-version-20261111');D=W/'p0/rekey';lock=(D/'controller.lock').open('a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
program=json.load(open(D/'program-objects.json'))
for f,h in program.items():assert sha(W/'x21env/joint/out'/f)==h
rows={}
for rr in ['r5g','r5i','r5j','r5k','r5l']:
 for r in json.load(open(D/(rr+'-results.json'))):
  if r['exit']==0:rows[r['module']]=r
for m,r in rows.items():
 assert sha(D/'src'/(m.replace('.','/')+'.lean'))==r['source_sha256'],m
 assert sha(D/'objs-x21'/(m.replace('.','/')+'.olean'))==r['object_sha256'],m
assert len(rows)==29
state=json.load(open(D/'r5l-state-reuse.json'))
for r in state:
 assert sha(W/'state-rekey/src'/(r['module']+'.lean'))==r['source_sha256']
 assert sha(W/'state-rekey/objs-x21'/(r['module']+'.olean'))==r['object_sha256']
r=dict(sealed_program_files_verified=program,clean_source_and_object_hashes_verified={m:dict(source_sha256=r['source_sha256'],object_sha256=r['object_sha256']) for m,r in rows.items()},state_dependencies_reused_by_reference_verified=state,overlay_modules=29,scope='compile-free final integrity verification',finished_utc=time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()))
(D/'r5-final-guard.json.new').write_text(json.dumps(r,indent=2)+'\n');(D/'r5-final-guard.json.new').replace(D/'r5-final-guard.json');print('FINAL GUARD PASS: 29 clean modules; sealed programs and 25 STATE dependencies unchanged')
