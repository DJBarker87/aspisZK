#!/usr/bin/env python3
"""Status: target not yet established. K3/C3 semantic plants of the wallet sampler."""
from pathlib import Path
import os,subprocess,hashlib,json
W=Path.home()/'project-offloads/future-version-20261111/wallet-2';crate=W/'src/crates/aspis-wallet';path=crate/'src/notes.rs';source=path.read_text()
out=W/'plants-18';out.mkdir(exist_ok=False)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH'];os.environ['CARGO_TARGET_DIR']=str(W/'target');os.environ['CARGO_BUILD_JOBS']='2'
rules=[('K3','if accepted_commitment(&commitment) {','if accepted_commitment(&commitment) && aspis_statement::pool_v1::pool_v1_pair_forest_deposit_lane_v1(&commitment).unwrap() == 0 {','k3_no_lane_conditioning'),('C3','commitment[7] != M31(0)','commitment[7] != M31(0) && commitment[0] == M31(0)','c2_c3_public_sentinel_only')]
results=[]
try:
    for item,old,new,test in rules:
        assert source.count(old)==1
        mutant=source.replace(old,new);path.write_text(mutant)
        for kind,expected in [('plant',101),('real',0)]:
            if kind=='real':path.write_text(source)
            log=out/f'{item}-{kind}.log'
            with log.open('w') as f:r=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib',test],cwd=crate,stdout=f,stderr=subprocess.STDOUT)
            text=log.read_text();assert r.returncode==expected and 'could not compile' not in text
            assert ('test result: FAILED' if kind=='plant' else 'test result: ok.') in text
        results.append(dict(item=item,test=test,plant='FIRE',plant_exit=101,real='PASS',real_exit=0,source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()))
        (out/'results.json').write_text(json.dumps(dict(status='target not yet established',results=results),indent=2)+'\n')
finally:path.write_text(source)
