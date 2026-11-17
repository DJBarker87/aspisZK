#!/usr/bin/env python3
"""Status: target not yet established. Sequential source mutations of the
single lane-owned build workspace, followed by restoration and focused tests.
No cross-tree artifact comparison and no prover invocation.
"""
from pathlib import Path
import os, subprocess, hashlib, json, signal
W=Path.home()/'project-offloads/future-version-20261111/wallet-1'
crate=W/'src/crates/aspis-wallet'
out=W/'plants-07'; out.mkdir(exist_ok=False)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ.get('PATH','')
os.environ['CARGO_TARGET_DIR']=str(W/'target-core')
os.environ['CARGO_BUILD_JOBS']='2'
rules=[
('B2','terminal.rs','data: encode_pair_forest_terminal_instruction_data_v1(&body, hints),',
 'data: encode_pair_forest_terminal_instruction_data_v1(&body, PoolV1PairForestTerminalBumpHintsV1 { current_page: hints.current_page ^ 1, ..hints }),','b1_b2_exact_request'),
('K6','envelope.rs','b"aspis:pool-v1:note-envelope:hpke-base:x25519-hkdf-sha256:chacha20poly1305:v1"',
 'b"aspis:pool-v1:note-envelope:hpke-base:x25519-hkdf-sha256:chacha20poly1305:v2"','fixed_suite_known_answer'),
('B3','spend.rs','used_key: keys[result.selected_account_index],','used_key: keys[0],','b3_unused_keys_order'),
('R1','spend.rs','|| result.selected_account_index != result.attempts - 1','|| false','r1_invalid_attempt_counts'),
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
