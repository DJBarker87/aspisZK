#!/usr/bin/env python3
"""Status: target not yet established. Compiled mutations, then restored PASS.
Only the lane's library source files are temporarily mutated; the running local
example binary and its Python adapter are never overwritten by this gate.
"""
from pathlib import Path
import hashlib,json,os,subprocess,signal
W=Path.home()/'project-offloads/future-version-20261111/wallet-2';crate=W/'src/crates/aspis-wallet'
out=W/'plants-13';out.mkdir(exist_ok=False)
os.environ['PATH']=str(Path.home()/'.cargo/bin')+':'+os.environ['PATH']
os.environ['CARGO_TARGET_DIR']=str(W/'target');os.environ['CARGO_BUILD_JOBS']='2'
rules=[
('K5-prime','deposit.rs','owner_key, amount: note.opening.value(), salt,','owner_key: [M31(0);8], amount: note.opening.value(), salt,','k5_prime_k6_deposit'),
('K6-deposit','deposit.rs','let payload = seal_note(note.viewing_key, &context, note.opening)?;','let payload = vec![42;144];','k5_prime_k6_deposit'),
('E1-base','upload.rs','rng.fill(&mut base_secret)?;','base_secret = [7;32];','e1_double_prime_seed_law'),
('E1-alphabet','upload.rs','draw & 63','draw & 31','e1_double_prime_full_uniform'),
('E1-duplicate','upload.rs','if keys[..i].contains(&keys[i])','if false','e1_double_prime_collision'),
('B3-unused-wire','upload.rs','AccountMeta::new_readonly(self.base, true)], data }','AccountMeta::new_readonly(self.base, true), AccountMeta::new_readonly(Pubkey::create_with_seed(&self.base,"BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB",&self.program).unwrap(),false)], data }','e1_double_prime_seed_law'),
('B1-readback','submission.rs','if rpc.read_owned(signer.address(),signer.program())? != artifact.proof()','if false','b1_corrupt_readback'),
('B1-close','submission.rs','vec![signer.close()]','vec![signer.writes(&[99])?.remove(0)]','b1_submission_one_approval'),
('B1-resources','submission.rs','if ix.program_id != budget || !ix.accounts.is_empty() || ix.data.len() != 5','if false','b1_only_resource_instructions'),
('R2-transcript','submission.rs','// Finish all pure validation before even asking for funding.','let _ = rpc.approve_funding(retained_payer,signer,&[])?;\n    // Finish all pure validation before even asking for funding.','r2_bad_binding'),
('P1-unknown','submission.rs','let result = rpc.execute_batch(&[terminal],signer,Some(&lookup))?;','let result = match rpc.execute_batch(&[terminal],signer,Some(&lookup)) { Ok(r)=>r, Err(_)=>vec![Finalized::Rejected] };','p1_finalized_rejection'),
]
originals={name:(crate/'src'/name).read_text() for _,name,*_ in rules}
for name,s in originals.items():(out/(name+'.original')).write_text(s)
def interrupted(*_):raise SystemExit('interrupted; restore originals')
signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGINT,interrupted)
results=[]
def run(item,kind,test):
    path=out/f'{item}-{kind}.log'
    with path.open('w') as log:r=subprocess.run(['cargo','+1.94.1','test','--release','--locked','--lib',test],cwd=crate,stdout=log,stderr=subprocess.STDOUT)
    return r.returncode,path.read_text()
try:
    for item,name,old,new,test in rules:
        source=originals[name];assert source.count(old)==1,(item,'non-unique mutation')
        path=crate/'src'/name;mutant=source.replace(old,new);path.write_text(mutant)
        code,log=run(item,'plant',test)
        assert code==101 and 'test result: FAILED' in log and 'could not compile' not in log,(item,'not a compiled FIRE')
        path.write_text(source);good,log=run(item,'real',test)
        assert good==0 and 'test result: ok.' in log,(item,'real did not pass')
        results.append(dict(item=item,test=test,plant_exit=code,plant='FIRE',real_exit=good,real='PASS',source_sha256=hashlib.sha256(source.encode()).hexdigest(),plant_sha256=hashlib.sha256(mutant.encode()).hexdigest()))
        (out/'results.json').write_text(json.dumps(dict(status='target not yet established',results=results),indent=2)+'\n')
        print(item,'FIRE then PASS',flush=True)
finally:
    for name,source in originals.items():(crate/'src'/name).write_text(source)
