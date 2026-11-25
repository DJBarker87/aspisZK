#!/usr/bin/env python3
"""Status: target not yet established. Isolated compiled negative mutations.
Every tree has a separate target. Never edit a running source or predecessor.
"""
from pathlib import Path
import hashlib,json,os,subprocess,signal
W=Path.home()/'project-offloads/future-version-20261111/wallet-3'
crate=W/'plant-src/crates/aspis-wallet'; out=W/'plants-18';out.mkdir(exist_ok=False)
os.environ.update(PATH=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH'],CARGO_TARGET_DIR=str(W/'plant-target'),CARGO_BUILD_JOBS='2',TMPDIR=str(W/'tmp'))
rules=[('KEEPER-preflight-transfer', 'src/submission.rs', '    crate::keeper::check_output_lane(\n        rpc,\n        deployment,\n        artifact.request(),\n        artifact.next_pair_index(),\n    )?;', '', 'keeper_missing_page_stops')]

def path(name):return (crate/name).resolve() if name.startswith('../') else crate/name
# Pinned source sits at crates/aspis-prover, one sibling above aspis-wallet.
rules=[(a,b.replace('../../aspis-prover','../aspis-prover'),c,d,e) for a,b,c,d,e in rules]
originals={b:path(b).read_text() for _,b,*_ in rules}
for name,s in originals.items():(out/(Path(name).name+'.original')).write_text(s)
results=[]
def run(item,kind,test):
    log=out/f'{item}-{kind}.log'
    with log.open('w') as f:r=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib',test],cwd=crate,stdout=f,stderr=subprocess.STDOUT)
    return r.returncode,log.read_text()
def stop(*_):raise SystemExit('interrupted; originals restored')
signal.signal(signal.SIGTERM,stop);signal.signal(signal.SIGINT,stop)
try:
    for item,name,old,new,test in rules:
        source=originals[name];assert source.count(old)==1,(item,'nonunique')
        mutant=source.replace(old,new);path(name).write_text(mutant)
        code,log=run(item,'plant',test)
        assert code==101 and 'test result: FAILED' in log and 'could not compile' not in log,(item,'not compiled FIRE')
        path(name).write_text(source)
        good,log=run(item,'real',test)
        assert good==0 and 'test result: ok.' in log,(item,'real failed')
        results.append(dict(item=item,test=test,plant_exit=code,plant='FIRE',real_exit=good,real='PASS',source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()))
        (out/'results.json').write_text(json.dumps(dict(status='target not yet established',results=results),indent=2)+'\n')
        print(item,'FIRE then PASS',flush=True)
finally:
    for name,source in originals.items():path(name).write_text(source)
