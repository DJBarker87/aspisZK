#!/usr/bin/env python3
"""Status: target not yet established. Isolated compiled negative mutations.
Every tree has a separate target. Never edit a running source or predecessor.
"""
from pathlib import Path
import hashlib,json,os,subprocess,signal
W=Path.home()/'project-offloads/future-version-20261111/wallet-3'
crate=W/'plant-src/crates/aspis-wallet'; out=W/'plants-13';out.mkdir(exist_ok=False)
os.environ.update(PATH=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH'],CARGO_TARGET_DIR=str(W/'plant-target'),CARGO_BUILD_JOBS='2',TMPDIR=str(W/'tmp'))
rules=[('DEPOSIT-rollover-flags', 'src/deposit.rs', 'AccountMeta::new_readonly(\n                pool_v1_root_page_address(&d.pool, &lane, current.page_number).0,', 'AccountMeta::new(\n                pool_v1_root_page_address(&d.pool, &lane, current.page_number).0,', 'k5_prime_k6_deposit'), ('TERMINAL-rollover-flags', 'src/terminal.rs', '        ro(page)\n', '        rw(page)\n', 'b1_b2_exact'), ('SESSION-allowance', 'src/session.rs', 'remaining.checked_sub(gross).ok_or(Error::SessionAllowance)', 'Ok(remaining.wrapping_sub(gross))', 'session_gross_allowance'), ('SESSION-binding', 'src/session.rs', 'if artifact.request() != &self.request || payer != self.payer', 'if false', 'session_one_approval'), ('SESSION-calls', 'src/session.rs', 'crate::spend::charge_call(&mut self.remaining_calls)', 'Ok(())', 'session_one_approval'), ('SESSION-one-approval', 'src/submission.rs', 'rpc.fund_authorized(retained_payer, signer, &funding_instructions)?', 'rpc.approve_funding(retained_payer, signer, &funding_instructions)?', 'session_one_approval'), ('KEEPER-preflight', 'src/submission.rs', '    crate::keeper::check_output_lane(\n        rpc,\n        deployment,\n        artifact.request(),\n        artifact.next_pair_index(),\n    )?;', '', 'keeper_missing_page_stops'), ('KEEPER-minimum', 'src/keeper.rs', 'let note = generate_note(1, asset)?;', 'let note = generate_note(2, asset)?;', 'keeper_operator_smallest'), ('KEEPER-lane', 'src/keeper.rs', '== lane\n', '== 0\n', 'keeper_operator_smallest'), ('KEEPER-full-page', 'src/keeper.rs', '        || root_history_location(index).page_number != root_history_location(index + 1).page_number', '', 'keeper_missing_full'), ('KEEPER-schedule', 'src/keeper.rs', 'missing || index % POOL_V1_ROOT_HISTORY_CAPACITY as u64 >= 254', 'false', 'keeper_missing_near_full'), ('E2-lock', 'src/ledger.rs', 'lock.try_lock_exclusive().map_err(|_| Error::Failed)?;', '', 'e2_exclusive_lock'), ('E2-rollback', 'src/ledger.rs', 'if current.get(name) != Some(record)', 'if false', 'e2_anchor_detects'), ('E2-sync-file', '../../aspis-prover/src/state_only_entropy.rs', 'match self.fs.sync_file(&file) {', 'match Ok::<(), F::Error>(()) {', 'e2_sync_precedes'), ('E2-sync-dir', '../../aspis-prover/src/state_only_entropy.rs', 'match self.fs.sync_dir() {', 'match Ok::<(), F::Error>(()) {', 'e2_sync_precedes')]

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
