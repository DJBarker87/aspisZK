#!/usr/bin/env python3
"""Status: target not yet established. Independent R1 count and K7 abort checks."""
from pathlib import Path
import hashlib,json,os,subprocess
W=Path.home()/'project-offloads/future-version-20261111/wallet-2';crate=W/'src/crates/aspis-wallet'
out=W/'plants-35';out.mkdir(exist_ok=False);tmp=W/'tmp';tmp.mkdir(exist_ok=True)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH'];os.environ['CARGO_TARGET_DIR']=str(W/'target');os.environ['CARGO_BUILD_JOBS']='2';os.environ['TMPDIR']=str(tmp)
originals={n:(crate/'src'/n).read_text() for n in ['spend.rs','upload.rs']}
results=[]
try:
    for item,name,test in [('R1-count','spend.rs','r1_invalid_attempt_counts'),('K7-key-draw','upload.rs','e1_rng_error_each_draw')]:
        source=originals[name]
        if item=='R1-count':
            a=source.index('    if result.attempts == 0');z=source.index('    // Audit,',a)
            mutant=source[:a]+'    if false { return Err(Error::InvalidPublication); }\n'+source[z:]
        else:
            mutant=source.replace('rng.fill(&mut base_secret)?;','let _ = rng.fill(&mut base_secret);').replace('rng.fill(&mut draw)?;','let _ = rng.fill(&mut draw);')
            assert mutant!=source
        path=crate/'src'/name;path.write_text(mutant)
        for kind,expected in [('plant',101),('real',0)]:
            if kind=='real':path.write_text(source)
            log=out/f'{item}-{kind}.log'
            with log.open('w') as f:r=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib',test],cwd=crate,stdout=f,stderr=subprocess.STDOUT)
            text=log.read_text();assert r.returncode==expected and 'could not compile' not in text
            assert ('test result: FAILED' if kind=='plant' else 'test result: ok.') in text
        results.append(dict(item=item,test=test,plant='FIRE',plant_exit=101,real='PASS',real_exit=0,source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()))
        (out/'results.json').write_text(json.dumps(dict(status='target not yet established',results=results),indent=2)+'\n')
finally:
    for n,s in originals.items():(crate/'src'/n).write_text(s)
