#!/usr/bin/env python3
"""Status: target not yet established. Pinned 256KiB heap contract regression."""
from pathlib import Path
import os,json,hashlib,subprocess
W=Path.home()/'project-offloads/future-version-20261111/wallet-2';crate=W/'src/crates/aspis-wallet';path=crate/'src/submission.rs';source=path.read_text()
out=W/'plants-32';out.mkdir(exist_ok=False);tmp=W/'tmp';tmp.mkdir(exist_ok=True)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH'];os.environ['CARGO_TARGET_DIR']=str(W/'target');os.environ['CARGO_BUILD_JOBS']='2';os.environ['TMPDIR']=str(tmp)
# Mutate the canonical builder's first heap instruction from 256 to 32 KiB;
# leave submit's independent requirement and test's pinned reference unchanged.
a=source.index('pub fn terminal_resources');z=source.index('pub fn validate_resources',a)
fragment=source[a:z];assert fragment.count('262144u32')==1
mutant=source[:a]+fragment.replace('262144u32','32768u32')+source[z:]
try:
    path.write_text(mutant)
    for kind,expected in [('plant',101),('real',0)]:
        if kind=='real':path.write_text(source)
        log=out/f'B1-heap-{kind}.log'
        with log.open('w') as f:r=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib','b1_pinned_heap_frame'],cwd=crate,stdout=f,stderr=subprocess.STDOUT)
        text=log.read_text();assert r.returncode==expected and 'could not compile' not in text
        assert ('test result: FAILED' if kind=='plant' else 'test result: ok.') in text
    (out/'results.json').write_text(json.dumps(dict(status='target not yet established',item='B1-heap-frame',plant='FIRE',plant_exit=101,real='PASS',real_exit=0,source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()),indent=2)+'\n')
finally:path.write_text(source)
subprocess.run(['cargo','+1.94.1','build','--release','--locked','--examples'],cwd=crate,check=True)
