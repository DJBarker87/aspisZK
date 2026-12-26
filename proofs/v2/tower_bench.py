#!/usr/bin/env python3
"""Write a diagnostic program and LiteSVM driver into a disposable pinned tree."""
from pathlib import Path
import sys
from tower import generate
root=Path(sys.argv[1]); evidence=Path(sys.argv[2]);s=generate(evidence)
header='''use aspis_core::field::{M31,CM31,QM31,WideExact};
use solana_program::{account_info::AccountInfo,entrypoint::ProgramResult,pubkey::Pubkey};
solana_program::entrypoint!(entry);
#[inline(never)] fn mark(id:u64){solana_program::log::sol_log_64(0x544f5745,id,0,0,0);solana_program::log::sol_log_compute_units();}
'''
s=header+s.replace("fn mul2(","fn mul2_direct(")
for d,typ in [(1,'M31'),(2,'CM31'),(4,'QM31'),(8,'WideExact')]:
    cv=lambda name: f'M31({name}[0])' if d==1 else (f'CM31::new(M31({name}[0]),M31({name}[1]))' if d==2 else f'QM31{{c0:CM31::new(M31({name}[0]),M31({name}[1])),c1:CM31::new(M31({name}[2]),M31({name}[3]))}}' if d==4 else f'wide({name})')
    ret=lambda name: f'[{name}.0]' if d==1 else (f'[{name}.a.0,{name}.b.0]' if d==2 else f'[{name}.c0.a.0,{name}.c0.b.0,{name}.c1.a.0,{name}.c1.b.0]' if d==4 else f'{name}.to_limbs()')
    s+=f'#[inline(always)] fn mul{d}(a:[u32;{d}],b:[u32;{d}])->[u32;{d}]{{let z={cv("a")}.mul({cv("b")});{ret("z")} }}\n'
    sq=f'{cv("a")}.mul({cv("a")})' if d==1 else f'{cv("a")}.square()'
    s+=f'#[inline(always)] fn sq{d}(a:[u32;{d}])->[u32;{d}]{{let z={sq};{ret("z")} }}\n'
s+='#[inline(always)] fn unused_sq2(a:[u32;2])->[u32;2]{let z=CM31::new(M31(a[0]),M31(a[1])).square();[z.a.0,z.b.0]}\n'
for d in (5,6,12):s+=f'#[inline(always)] fn sq{d}(a:[u32;{d}])->[u32;{d}]{{mul{d}(a,a)}}\n'
s+='''#[inline(always)] fn wide(a:[u32;8])->WideExact{WideExact::new(QM31{c0:CM31::new(M31(a[0]),M31(a[1])),c1:CM31::new(M31(a[2]),M31(a[3]))},QM31{c0:CM31::new(M31(a[4]),M31(a[5])),c1:CM31::new(M31(a[6]),M31(a[7]))})}\n'''
s+='pub fn entry(_: &Pubkey,_:&[AccountInfo],data:&[u8])->ProgramResult{let seed=data.first().copied().unwrap_or(17) as u32;mark(0);mark(1);\n'
for d in (1,2,4,5,6,8,12):
    s+=f'{{let mut a:[u32;{d}]=core::array::from_fn(|i|1234567*(i as u32+seed));let b:[u32;{d}]=core::array::from_fn(|i|7654321*(i as u32+1));\n'
    s+='let raw=a.map(|x|x as u64*2147483646);\n'
    for op,expr in [(0,f'mul{d}(core::hint::black_box(a),core::hint::black_box(b))'),(1,f'sq{d}(core::hint::black_box(a))'),(2,'core::array::from_fn(|j|{let z=core::hint::black_box(a[j])+core::hint::black_box(b[j]);if z>=P as u32{z-P as u32}else{z}})'),(3,'core::array::from_fn(|j|red(core::hint::black_box(raw[j])))'),(5,'core::array::from_fn(|j|red(core::hint::black_box(a[j]) as u64*core::hint::black_box(b[0]) as u64))'),(6,'core::hint::black_box(a)')]:
        s+=f'mark({d*100+op*2});for _ in 0..128{{a={expr};}}core::hint::black_box(a);mark({d*100+op*2+1});\n'
    # Cost per dot term, including push and final canonicalisation amortised over 128.
    product='core::hint::black_box(a).opening2_product_folds(core::hint::black_box(b))' # special below
    s+=f'let mut acc=[0u64;{d}];mark({d*100+8});for _ in 0..128{{let z=mul{d}(core::hint::black_box(a),core::hint::black_box(b));for j in 0..{d}{{acc[j]+=z[j] as u64;}}core::hint::black_box(&mut acc);}}let z=acc.map(red);core::hint::black_box(z);mark({d*100+9});}}\n'
s=s.replace('let z=mul8(core::hint::black_box(a),core::hint::black_box(b));for','let z=wide(core::hint::black_box(a)).opening2_product_folds(wide(core::hint::black_box(b)));for')
s+='Ok(())}\n'
(root/'programs/r1-cost-probe/src/lib.rs').write_text(s)
runner='''use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_message::{Message,VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;
fn main(){let args:Vec<_>=std::env::args().collect();let id=Address::new_from_array([77;32]);let payer=Address::new_from_array([78;32]);
let mut svm=LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
let mut budget=solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);budget.compute_unit_limit=1_400_000;svm=svm.with_compute_budget(budget);
svm.add_program(id,&std::fs::read(&args[1]).unwrap()).unwrap();svm.airdrop(&payer,1_000_000_000).unwrap();
for seed in [17u8,23,31]{let ix=Instruction{program_id:id,accounts:vec![],data:vec![seed]};let msg=VersionedMessage::Legacy(Message::new(&[ix],Some(&payer)));let tx=VersionedTransaction{signatures:vec![Default::default()],message:msg};
let result=svm.send_transaction(tx);let meta=match result{Ok(m)=>m,Err(e)=>panic!("{e:?}")};println!("SEED {seed} CU {}",meta.compute_units_consumed);for log in meta.logs{println!("{log}");}}}
'''
(root/'stage/proofs/emission/r1-cost-probe/src/bin/tower_bench.rs').write_text(runner)
