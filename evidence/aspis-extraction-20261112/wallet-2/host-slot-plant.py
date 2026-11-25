#!/usr/bin/env python3
"""Status: target not yet established. Current-slot/ancestor-slot regression."""
from pathlib import Path
import hashlib,json,os,subprocess
W=Path.home()/'project-offloads/future-version-20261111/wallet-2';crate=W/'src/crates/aspis-wallet';path=crate/'src/submission.rs';source=path.read_text()
out=W/'plants-28';out.mkdir(exist_ok=False)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH'];os.environ['CARGO_TARGET_DIR']=str(W/'target');os.environ['CARGO_BUILD_JOBS']='2'
old='let slot = rpc.recent_slot()?;';new='let slot = rpc.slot()?;';assert source.count(old)==1
try:
    mutant=source.replace(old,new);path.write_text(mutant)
    for kind,expected in [('plant',101),('real',0)]:
        if kind=='real':path.write_text(source)
        log=out/f'B1-slot-{kind}.log'
        with log.open('w') as f:r=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib','b1_submission_one_approval'],cwd=crate,stdout=f,stderr=subprocess.STDOUT)
        text=log.read_text();assert r.returncode==expected and 'could not compile' not in text
        assert ('test result: FAILED' if kind=='plant' else 'test result: ok.') in text
    (out/'results.json').write_text(json.dumps(dict(status='target not yet established',item='B1-recent-slot',plant='FIRE',plant_exit=101,real='PASS',real_exit=0,source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()),indent=2)+'\n')
finally:path.write_text(source)
subprocess.run(['cargo','+1.94.1','build','--release','--locked','--example','local'],cwd=crate,check=True)
