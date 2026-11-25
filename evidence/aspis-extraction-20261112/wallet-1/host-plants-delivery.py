#!/usr/bin/env python3
"""Status: target not yet established. Sequential source mutations of the
single lane-owned build workspace, followed by restoration and focused tests.
No cross-tree artifact comparison and no prover invocation.
"""
from pathlib import Path
import os, subprocess, hashlib, json, signal
W=Path.home()/'project-offloads/future-version-20261111/wallet-1'
crate=W/'src/crates/aspis-wallet'
out=W/'plants-12'; out.mkdir(exist_ok=False)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ.get('PATH','')
os.environ['CARGO_TARGET_DIR']=str(W/'target-core')
os.environ['CARGO_BUILD_JOBS']='2'
rules=[
('K6-slot','delivery.rs','let change_index = first_index + u64::from(recipient_cm.is_some());',
 'let change_index = first_index + 1;','k6_delivery_binds_note_commitment'),
]
originals={name:(crate/'src'/name).read_text() for _,name,*_ in rules}
for name,source in originals.items(): (out/(name+'.original')).write_text(source)
def stop(*_): raise SystemExit('interrupted: restoring source')
signal.signal(signal.SIGTERM,stop); signal.signal(signal.SIGINT,stop)
results=[]
def run(item,kind,test):
    with (out/f'{item}-{kind}.log').open('w') as log:
        p=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib',test],cwd=crate,stdout=log,stderr=subprocess.STDOUT)
    return p.returncode,(out/f'{item}-{kind}.log').read_text()
try:
    for item,name,old,new,test in rules:
        path=crate/'src'/name; source=originals[name]
        assert source.count(old)==1,(item,'mutation not unique')
        mutant=source.replace(old,new)
        path.write_text(mutant)
        bad,log=run(item,'plant',test)
        assert bad==101 and 'test result: FAILED' in log and 'could not compile' not in log,(item,'plant did not FIRE')
        path.write_text(source)
        good,log=run(item,'real',test)
        assert good==0 and 'test result: ok.' in log,(item,'real did not pass')
        results.append(dict(item=item,test=test,plant_exit=bad,plant='FIRE',real_exit=good,real='PASS',
            source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()))
        (out/'results.json').write_text(json.dumps(dict(status='target not yet established',results=results),indent=2)+'\n')
        print(item,'FIRE then PASS',flush=True)
finally:
    for name,source in originals.items(): (crate/'src'/name).write_text(source)
