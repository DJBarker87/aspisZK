//! Dev-only numeric measurements of the public coverage predicate.
use super::*;
use alloc::format;
use aspis_prover::{r0_fixture::Fixture, HOST_HASH};
use aspis_statement::pool_v1::*;
use core::cell::RefCell;
use std::time::Instant;
#[derive(Default)]
struct Control { tape: Vec<[u8;32]>, index: usize, replay: bool, word: usize, delta: u32 }
std::thread_local! { static CONTROL: RefCell<Control> = RefCell::new(Control::default()); }
#[derive(Clone,Copy)]
struct ProbeHash;
impl Digest32 for ProbeHash {
    fn digest(&self, parts: &[&[u8]]) -> [u8;32] {
        let mut out=HOST_HASH(parts);
        CONTROL.with(|cell| {
            let mut c=cell.borrow_mut();
            if parts.len()==2 && parts[0].len()==32 && parts[1]==[1] {
                let i=c.index; c.index+=1;
                if c.replay && i<c.tape.len() { out=c.tape[i]; } else { c.tape.push(out); }
            }
            if parts.len()==3 && parts[0]==b"aspis:state-only:private-mask-expand:v1" {
                let block=u64::from_le_bytes(parts[2].try_into().unwrap()) as usize;
                if c.word/8==block {
                    let at=4*(c.word%8);
                    let x=u32::from_le_bytes(out[at..at+4].try_into().unwrap()) & 0x7fffffff;
                    assert!(x<aspis_core::field::P);
                    let y=M31(x).add(M31(c.delta));
                    out[at..at+4].copy_from_slice(&y.0.to_le_bytes());
                }
            }
        }); out
    }
}
fn control(replay:bool,word:usize,delta:u32) {
    CONTROL.with(|c| {let mut c=c.borrow_mut(); c.index=0;c.replay=replay;c.word=word;c.delta=delta;if !replay {c.tape.clear();}});
}
struct FieldBackend;
fn values(bytes:&[u8])->Vec<K> {
    let mut at=32;let mut out=Vec::new();
    for row in 0..27 {
        let n=crate::r1_wire::row_shape(row).unwrap().1;
        if row>=14 { for b in bytes[at+5..at+5+n].chunks_exact(32) {out.push(K::from_le_bytes(&b[..16]).unwrap());} }
        at+=5+n;
    }out
}
fn fixture_pair(withdrawal: bool, tag: u8, flip: Option<bool>) -> Fixture {
    fixture_pair_with_change(withdrawal, tag, flip, 750)
}
fn fixture_pair_with_change(withdrawal: bool, tag: u8, flip: Option<bool>, change_value: u32) -> Fixture {
    let mut empty = [[M31::ZERO; 8]; 21];
    empty[0] = pool_v1_tree_parent(&[M31::ZERO; 8], &[M31::ZERO; 8]);
    for i in 0..20 {
        empty[i + 1] = pool_v1_tree_parent(&empty[i], &empty[i]);
    }
    let snapshot = PoolV1PairLiveSnapshotV1 {
        pool: [tag; 32],
        deployment_domain: [5; 32],
        sequence: 0,
        next_pair_index: 0,
        current_root: empty[20],
        frontier: core::array::from_fn(|i| empty[i]),
    };
    let mut f = aspis_prover::v7_pair_forest_fixture::prepare_v7_pair_forest_transfer_fixture_v1(
        [tag; 32], [2; 32], [3; 32], 0, [5; 32], snapshot,
    )
    .unwrap();
    if let Some(flip)=flip {
        let input=&mut f.witness.input;
        let mut root=input.pair.pair_leaf.leaf_digest().unwrap();
        for level in 0..20 {
            let sibling=input.pair.membership.siblings[level];
            root=if (input.pair.membership.index>>level)&1==0 {pool_v1_tree_parent(&root,&sibling)} else {pool_v1_tree_parent(&sibling,&root)};
        }
        input.super_root_siblings[0]=root;
        input.super_root_directions[0]=flip;
        for level in 0..3 {
            root=if input.super_root_directions[level] {pool_v1_tree_parent(&input.super_root_siblings[level],&root)} else {pool_v1_tree_parent(&root,&input.super_root_siblings[level])};
        }
        f.public.anchor_root=root;
    }
    let context = PoolV1PaymentRelationContextV1 {
        runtime_binding: PoolV1PaymentRuntimeBindingV1 {
            pool: f.public.pool,
            deployment_domain: f.public.deployment_domain,
            anchor_sequence: f.public.anchor_sequence,
            anchor_root: f.public.anchor_root,
            asset_id: f.public.asset_id,
        },
        spent_nullifiers: &[],
    };
    if !withdrawal {
        let compiled = compile_pool_v1_pair_forest_private_transfer_merged_c1_v1(
            &f.public, &f.witness, context, snapshot,
        )
        .unwrap();
        let mut common=*f.statement.common();
        common.historical_global_anchor=f.public.anchor_root;
        common.lane_transition=compiled.public_statement;
        return Fixture { statement: PoolV1PairForestTerminalStatementV1::PrivateTransfer {common,public:f.public}, compiled };
    }
    let change = PoolV1OutputNoteWitnessV1 {
        owner_key: core::array::from_fn(|i| M31(701 + 17 * i as u32)),
        salt: core::array::from_fn(|i| M31(801 + 17 * i as u32)),
        value: change_value,
    };
    let public = PoolV1WithdrawalPublicV1 {
        fee_amount: 0,
        fee_payout_token_account: [0; 32],
        delivery_digest: [0; 32],
        pool: f.public.pool,
        deployment_domain: f.public.deployment_domain,
        anchor_sequence: f.public.anchor_sequence,
        anchor_root: f.public.anchor_root,
        nullifier: f.public.nullifier,
        asset_id: f.public.asset_id,
        amount: f.witness.input.pair.value - change_value,
        destination_token_account: [6; 32],
        change_commitment: pool_v1_note_commitment(
            &change.owner_key,
            change.value,
            f.public.asset_id,
            &change.salt,
        ),
    };
    let witness = PoolV1PairForestWithdrawalWitnessV1 {
        input: f.witness.input,
        change,
    };
    let compiled =
        compile_pool_v1_pair_forest_withdrawal_merged_c1_v1(&public, &witness, context, snapshot)
            .unwrap();
    let mut common = *f.statement.common();
    common.historical_global_anchor=f.public.anchor_root;
    common.lane_transition = compiled.public_statement;
    Fixture {
        statement: PoolV1PairForestTerminalStatementV1::Withdrawal { common, public },
        compiled,
    }
}
fn limbs(k:K)->[M31;4] { [k.c0.a,k.c0.b,k.c1.a,k.c1.b] }
fn projection(v:&[M31;1024],s:&crate::host_semantic::BuiltSemantics<ProbeHash>,queries:&[u32;22])->Vec<M31> {
    let mut out=Vec::new();
    let lifted:Vec<K>=v.iter().copied().map(K::from_m31).collect();
    for at in crate::r1_wire::statement_points(&s.alpha) {
        out.extend(limbs(aspis_statement::multilinear_evaluate_qm31(&lifted,&at).unwrap()));
    }
    let c=Variant::S2.coefficients(v);
    let kc=core::array::from_fn(|i|K::from_m31(c[i]));
    out.extend(limbs(crate::host_semantic::extra(&kc,s.alpha[8],s.alpha[9])));
    for z in s.z {
        out.extend(limbs(r0::encoder::eval_message(&kc,Point{x:z.x,y:z.y})));
    }
    for &u in queries {out.extend(crate::sim::encode_at(&c,u as usize));}
    assert_eq!(out.len(),112);out
}
fn field_limbs(bytes:&[u8])->Vec<M31> {
    bytes.chunks_exact(4).map(|b| {let n=u32::from_le_bytes(b.try_into().unwrap());assert!(n<aspis_core::field::P);M31(n)}).collect()
}
struct Probe2Backend([[u8;32];2]);
impl crate::host_semantic::Commitments for Probe2Backend {
    fn c1(&mut self,_:[crate::host_semantic::Column<'_>;27])->Result<[u8;32],SError>{Ok(self.0[0])}
    fn c2(&mut self,_:[&[K;1024];2])->Result<[u8;32],SError>{Ok(self.0[1])}
}
// Probe 2: field boundary only; source operations, no commitment tree build.
fn probe2_semantic(f:&Fixture, seed:[u8;32])->BuiltSemantics<ProbeHash> {
    let pb=f.public().public_bytes().unwrap();
    let fs=|domain:&[u8]|fixture_secret(HOST_HASH,domain,&seed,&pb,Variant::S2).unwrap();
    let nonce=fs(b"UNPROVED:R1:fixture-mask-nonce");
    let context=StateOnlyHidingContext::pool_v1_pair_forest_v1(HOST_HASH(&[&pb]),nonce);
    let secrets=StateOnlyAttemptSecrets::deterministic_spend_fixture(nonce,fs(b"UNPROVED:R1:fixture-field-entropy"),fs(b"UNPROVED:R1:fixture-leaf-seed"));
    let mut store=InMemoryStateOnlyMaskNonceStore::default();
    let (reserved,material)=secrets.reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(ProbeHash,HOST_HASH(&[b"UNPROVED:R1:P3:PRIVATE-ATTEMPT",&pb,&[Variant::S2.tag()],&context.encode()]),context,&mut store).unwrap();
    let mut c1=f.compiled.semantic_c1.clone();
    let a=apply_pool_v1_pair_forest_mask_material_v1(&mut c1,material).unwrap();
    let d:[K;1024]=reserved.derive_pool_v1_pair_forest_zero_factor_d_with_digest(ProbeHash,context).unwrap().try_into().unwrap();
    let mut backend=Probe2Backend([HOST_HASH(&[b"probe2-fixed-root-v1",&[0],&seed,&pb]),HOST_HASH(&[b"probe2-fixed-root-v1",&[1],&seed,&pb])]);
    crate::host_semantic::guard4_fixture::build_with_material(f.public(),&f.compiled,&c1,&a.mask_only_c1,&d,a.g.as_slice().try_into().unwrap(),a.h1_padding.as_slice().try_into().unwrap(),&mut backend,ProbeHash,Variant::S2).unwrap()
}
fn probe2_compact(f:&Fixture,s:&BuiltSemantics<ProbeHash>)->Vec<u8> {
    CONTROL.with(|c|c.borrow_mut().index=27);
    use crate::compact;
    let messages:Vec<Message<E>>=s.columns.iter().map(|v|core::array::from_fn(|i|E::from_qm31(v[i]))).collect();
    let c=opening_coefficients(Variant::S2,&messages);
    let y=opening_claim_bytes(&c,Point{x:E::from_qm31(s.z[1].x),y:E::from_qm31(s.z[1].y)});
    let mut t=Transcript::new(ProbeHash,s.transcript.state(),Variant::S2);
    let gamma=t.scalar(27,&y,true);let q=opening_batch(&c,&crate::weights::powers::<29>(gamma));
    let w=Weights::new(Variant::S2,&s.alpha,&s.z).unwrap();let inactive=opening_inactive(&q,&w);
    let kappa=t.scalar(28,&inactive.to_le_bytes(),false);let weights=w.materialize(kappa).unwrap();
    let r0=round(&q,&weights);let a0=t.scalar(29,&encoded_slice(&r0),false);
    let q1=fold(&q,a0,false);let w1=fold(&weights,a0,true);let r1=round(&q1,&w1);
    let mut payload=vec![73;32];payload.extend(encoded_slice(&r1));let a1=t.scalar(30,&payload,false);
    let fin=fold(&q1,a1,false);let queries=t.queries(31,&encoded_slice(&fin)).unwrap();let _rho=t.scalar_k(32,&[]);
    let mut compact=Vec::new();compact.extend(compact::MAGIC);compact.extend([Variant::S2.tag(),0,0,0,0,0,0,0]);
    compact::compact_semantic(&s.bytes,&mut compact).unwrap();compact::compact_values(&y,&mut compact).unwrap();
    compact.extend(inactive.to_le_bytes());compact.extend(encoded_slice(&r0));compact.extend([73;32]);compact.extend(encoded_slice(&r1));compact.extend(encoded_slice(&fin));
    assert_eq!(compact.len(),compact::OFF_OPENINGS);
    for &u in &queries {
        let vals:Vec<_>=c.iter().map(|v|crate::sim::encode_at(v,u as usize)).collect();
        for j in 0..4 {for lane in 0..26 {compact.extend(&vals[lane][j].to_le_bytes()[..4]);}compact.extend(&vals[28][j].to_le_bytes()[..16]);}
        for j in 0..4 {for lane in 26..28 {compact.extend(&vals[lane][j].to_le_bytes()[..16]);}}
        compact.extend([0;64]);
        for j in 0..4 {compact.extend(crate::sim::eval_at(&q1,4*(u as usize/4)+j).to_le_bytes());}
        compact.extend([0;32]);
    }
    compact.resize(compact::PROOF_BYTES,0);
    compact
}
struct Probe2Geo { gamma:E, a0:E, a1:E, queries:[u32;22], weights:Vec<E>, w:alloc::boxed::Box<Weights> }
fn probe2_geo(s:&BuiltSemantics<ProbeHash>)->Probe2Geo {
    let messages:Vec<Message<E>>=s.columns.iter().map(|v|core::array::from_fn(|i|E::from_qm31(v[i]))).collect();
    let c=opening_coefficients(Variant::S2,&messages);
    let y=opening_claim_bytes(&c,Point{x:E::from_qm31(s.z[1].x),y:E::from_qm31(s.z[1].y)});
    let mut t=Transcript::new(ProbeHash,s.transcript.state(),Variant::S2);
    let gamma=t.scalar(27,&y,true);let q=opening_batch(&c,&crate::weights::powers::<29>(gamma));
    let w=Weights::new(Variant::S2,&s.alpha,&s.z).unwrap();let inactive=opening_inactive(&q,&w);
    let kappa=t.scalar(28,&inactive.to_le_bytes(),false);let weights=w.materialize(kappa).unwrap();
    let a0=t.scalar(29,&encoded_slice(&round(&q,&weights)),false);
    let q1=fold(&q,a0,false);let w1=fold(&weights,a0,true);
    let mut payload=vec![73;32];payload.extend(encoded_slice(&round(&q1,&w1)));
    let a1=t.scalar(30,&payload,false);let fin=fold(&q1,a1,false);let queries=t.queries(31,&encoded_slice(&fin)).unwrap();let _=t.scalar_k(32,&[]);
    Probe2Geo{gamma,a0,a1,queries,weights,w}
}
fn probe2_global(c:&[E],g:&Probe2Geo)->Vec<E> {
    let q1=fold(c,g.a0,false);let w1=fold(&g.weights,g.a0,true);
    let mut out=vec![opening_inactive(c,&g.w)];out.extend(round(c,&g.weights));out.extend(round(&q1,&w1));out.extend(fold(&q1,g.a1,false));for &u in &g.queries {for j in 0..4 {out.push(crate::sim::eval_at(&q1,4*(u as usize/4)+j));}}out
}
fn probe2_linear_columns(v:&[Vec<K>;29],s:&BuiltSemantics<ProbeHash>,g:&Probe2Geo)->Vec<M31> {
    let mut out=Vec::new();let mut q=vec![E::ZERO;1024];let gp=crate::weights::powers::<29>(g.gamma);
    for lane in 0..29 {
        let c=Variant::S2.coefficients(<&[K;1024]>::try_from(v[lane].as_slice()).unwrap());
        let mut ks=Vec::new();for p in crate::r1_wire::statement_points(&s.alpha) {ks.push(crate::host_semantic::guard4_fixture::fast_mle(&v[lane],&p));}
        ks.push(crate::host_semantic::extra(&c,s.alpha[8],s.alpha[9]));
        for z in s.z {ks.push(r0::encoder::eval_message(&c,Point{x:z.x,y:z.y}));}
        for k in ks {out.extend(limbs(k));}
        for &u in &g.queries {for k in crate::sim::encode_at(&c,u as usize) {if lane<26 {assert_eq!(k.c0.b,M31::ZERO);assert_eq!(k.c1,CM31::ZERO);out.push(k.c0.a);}else{out.extend(limbs(k));}}}
        for j in 0..1024 {q[j]=q[j].add(gp[lane].mul_qm31(c[j]));}
    }
    assert_eq!(out.len(),4040);
    out.extend(vec![M31::ZERO;1124]);for e in probe2_global(&q,g) {out.extend(field_limbs(&e.to_le_bytes()));}assert_eq!(out.len(),6500);out
}
fn probe2_lane_offset(lane:usize)->usize {if lane<26 {112*lane}else{112*26+376*(lane-26)}}
fn probe2_column(lane:usize,limb:usize,pr:&[M31],sem:&[K],glob:&[E],gamma:E)->Vec<M31> {
    let k=aspis_core::state_only_hiding::state_only_mask_tower_basis(limb);let mut v=vec![M31::ZERO;6500];let at=probe2_lane_offset(lane);
    for j in 0..6 {let z=K::from_le_bytes(&pr[4*j..4*j+4].iter().flat_map(|m|m.0.to_le_bytes()).collect::<Vec<_>>()).unwrap().mul(k);v[at+4*j..at+4*j+4].copy_from_slice(&limbs(z));}
    if lane<26 {v[at+24..at+112].copy_from_slice(&pr[24..112]);}else{for j in 0..88 {v[at+24+4*j..at+28+4*j].copy_from_slice(&limbs(k.mul_m31(pr[24+j])));}}
    for (j,x) in sem.iter().enumerate(){v[4040+4*j..4044+4*j].copy_from_slice(&limbs(x.mul(k)));}
    let scale=gamma.pow(lane as u64).mul_qm31(k);for (j,x) in glob.iter().enumerate(){v[5164+8*j..5172+8*j].copy_from_slice(&field_limbs(&x.mul(scale).to_le_bytes()));}v
}
fn probe2_dot(a:&[M31],b:&[M31])->M31 {a.iter().zip(b).fold(M31::ZERO,|s,(a,b)|s.add(a.mul(*b)))}
// Canonical-input test arithmetic, differential checked below against source M31.
#[inline(always)]
fn r6_submul(v:&mut[M31],b:&[M31],x:M31){assert_eq!(v.len(),b.len());for(a,b)in v.iter_mut().zip(b){let p=u64::from(x.0)*u64::from(b.0);let q=((p&2147483647)+(p>>31))as u32;let q=if q>=2147483647{q-2147483647}else{q};let d=a.0+2147483647-q;a.0=if d>=2147483647{d-2147483647}else{d};}}
#[test]
fn rankprobe6_arithmetic(){let mut a=vec![M31::ZERO;4096];let mut b=a.clone();let mut seed=7u64;for i in 0..4096{seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);a[i]=M31(((seed>>32)%2147483647)as u32);seed=seed.wrapping_mul(6364136223846793005).wrapping_add(1);b[i]=M31(((seed>>32)%2147483647)as u32);}for x in [M31::ZERO,M31::ONE,M31(2147483646),M31(1<<30),M31(172803991)]{let mut got=a.clone();r6_submul(&mut got,&b,x);for i in 0..4096{assert_eq!(got[i],a[i].sub(x.mul(b[i])));}}std::println!("R6_ARITHMETIC checked=20480 matches_source=true");}
// Test-only exact posterior image chart. Prefix-first column echelon implements
// R and N without materialising the 18414 x 17330 kernel matrix.
#[derive(Clone)]
struct R6Basis { rows:Vec<Option<Vec<M31>>>, rank:usize }
impl R6Basis {
 fn new(n:usize)->Self{Self{rows:vec![None;n],rank:0}}
 fn reduce(&self,v:&mut [M31],limit:usize){for i in 0..limit{let x=v[i];if x!=M31::ZERO{if let Some(b)=&self.rows[i]{r6_submul(&mut v[i..b.len()],&b[i..],x);}}}}
 fn insert(&mut self,mut v:Vec<M31>)->Option<usize>{let mut end=v.iter().rposition(|x|*x!=M31::ZERO).map_or(0,|j|j+1);for i in 0..v.len(){if i>=end{break}let x=v[i];if x==M31::ZERO{continue}if let Some(b)=&self.rows[i]{end=end.max(b.len());r6_submul(&mut v[i..b.len()],&b[i..],x);}else{let inv=x.inv();for j in i..end{v[j]=v[j].mul(inv)}v.truncate(end);self.rows[i]=Some(v);self.rank+=1;return Some(i)}}None}
 fn residual(&self,mut v:Vec<M31>)->Vec<M31>{let n=v.len();self.reduce(&mut v,n);v}
 fn dual(&self,i:usize)->Vec<M31>{let mut d=vec![M31::ZERO;self.rows.len()];d[i]=M31::ONE;for j in (0..self.rows.len()).rev(){if let Some(b)=&self.rows[j]{let mut x=M31::ZERO;for k in j..b.len(){x=x.add(d[k].mul(b[k]));}d[j]=d[j].sub(x);}}d}
 fn suffix(&self)->Self{let mut b=Self::new(self.rows.len()-1084);for i in 1084..self.rows.len(){if let Some(r)=&self.rows[i]{let mut v=r[1084..].to_vec();v.resize(b.rows.len(),M31::ZERO);assert_eq!(b.insert(v),Some(i-1084));}}b}
}
fn r6_free(v:&[K])->Vec<M31>{let mut out=Vec::new();out.extend(limbs(v[0]));for r in 0..10{for j in 1..28{out.extend(limbs(v[1+28*r+j]));}}out}
// Execution-order suffix selection: all additive own row25, endpoints,
// shared inactive/folds/final, own original then shared folded per query.
// Trace-only own records are inventoried separately, not demanded of masks.
fn r6_ids()->Vec<usize>{let mut out=Vec::new();for stage in 0..3{for lane in 16..29{let at=probe2_lane_offset(lane);out.extend(if stage==0{at..at+16}else if stage==1{at+16..at+20}else{at+20..at+24});}}out.extend(5164..5796);for q in 0..22{for lane in 16..29{let at=probe2_lane_offset(lane);let width=if lane<26{4}else{16};out.extend(at+24+width*q..at+24+width*(q+1));}out.extend(5796+32*q..5828+32*q);}assert_eq!(out.len(),3584);out}
fn r6_pack(sem:&[K],full:&[M31],ids:&[usize])->Vec<M31>{let mut v=r6_free(sem);v.extend(ids.iter().map(|&i|full[i]));v}
fn r6_round25(v:&[M31])->Vec<M31>{v[1084..1084+208].to_vec()}
fn r6_save(path:&str,v:&[M31]){std::fs::write(path,v.iter().flat_map(|x|x.0.to_le_bytes()).collect::<Vec<_>>()).unwrap();}
fn r6_check_separator(b:&R6Basis,v:&[M31],label:&str,out:&str)->bool{let residual=b.residual(v.to_vec());if let Some(i)=residual.iter().position(|x|*x!=M31::ZERO){let d=b.dual(i);for r in b.rows.iter().flatten(){assert_eq!(probe2_dot(&d[..r.len()],r),M31::ZERO);}assert_eq!(probe2_dot(&d,v),residual[i]);r6_save(&format!("{out}/{label}.separator.m31"),&d);std::println!("R6_SEPARATOR label={label} completing_suffix_row={i} gap={} support={} checked=true",residual[i].0,d.iter().filter(|x|**x!=M31::ZERO).count());false}else{true}}
fn r6_append_cert(v:&mut Vec<M31>,map:&[Vec<M31>],final_at:usize){let mut out=vec![M31::ZERO;96];for i in 0..512{let x=v.get(final_at+i).copied().unwrap_or(M31::ZERO);if x!=M31::ZERO{r6_submul(&mut out,&map[i],x.neg());}}v.extend(out);}
mod rank5_public {
use std::{vec,vec::Vec,format};
use aspis_core::r0::CodeField;
// Fixture arithmetic only. Source weight association is checked by capture.rs.
use aspis_core::field::{M31,QM31 as K};
use aspis_core::state_only_hiding as hiding;
use std::time::Instant;
pub const N:usize=1292; // 4 + 10*108 + 208; terminal is checked as a derived row.
pub fn limbs(x:K)->[M31;4]{[x.c0.a,x.c0.b,x.c1.a,x.c1.b]}
fn poly(a:K,b:M31,e:usize)->Vec<K>{let mut v=vec![K::ZERO;e+1];v[0]=K::ONE;for d in 0..e{for k in (0..=d+1).rev(){v[k]=v[k].mul(a).add(if k==0{K::ZERO}else{v[k-1].mul_m31(b)});}}v}
fn at(alpha:&[K;10],row:usize)->K{let mut v=K::ONE;for i in 0..10{v=v.mul(if row>>(9-i)&1==0{K::ONE.sub(alpha[i])}else{alpha[i]});}v}
fn tau(j:usize)->usize{let t=[3,4,2,0,1];let mut r=0;for d in 0..5{r|=((j>>(2*d))&3)<<(2*t[d]);}r}
pub fn coefficients(alpha:&[K;10],active:&[u16;64],lane:usize)->Vec<Vec<K>>{
 let dep=(0..1024).find(|&r|active[r>>4]&(1<<(r&15))==0).unwrap();assert_eq!(dep,0);
 let mut out=vec![vec![K::ZERO;271];1024];
 if lane==28{
  for j in 0..56{let r=tau(j);let k=j%28;out[r][0]=out[r][0].add(K::from_m31(M31(if k==0{1024}else{512})));
   if k>0{let i=8+j/28;out[r][1+27*i+k-1]=out[r][1+27*i+k-1].add(K::from_m31(M31(if i==8{2}else{1})));}
  }
 }else{
  let family=if lane==27{16}else{0};let exponent=if lane==27{26}else{[1,3,5,7,9,11,15,17,19,21][lane-16]};let beta=if lane==27{K::ONE}else{hiding::state_only_mask_tower_basis((lane-16)&3)};
  let weights:[M31;10]=core::array::from_fn(|i|M31((3+22*i+family*(17+8*i))as u32));
  for row in 0..1024{let a=(0..10).fold(M31::ZERO,|a,i|if row>>(9-i)&1!=0{a.add(weights[i])}else{a});out[row][0]=beta.mul_m31(a.pow(exponent as u64).add(if lane==27{M31::ONE}else{M31::ZERO}));}
  let mut prefix=vec![K::ONE;1024];
  for i in 0..10{let suffixn=1<<(9-i);let pre=(0..i).fold(K::ZERO,|a,j|a.add(alpha[j].mul_m31(weights[j])));
   let cache:Vec<Vec<K>>=(0..suffixn).map(|s|{let a=(i+1..10).fold(pre,|a,j|if s>>(9-j)&1!=0{a.add(K::from_m31(weights[j]))}else{a});let mut p=poly(a,weights[i],exponent);if lane==27{p[0]=p[0].add(K::ONE)}p}).collect();
   for row in 0..1024{let p=&cache[row&(suffixn-1)];let bit=row>>(9-i)&1;let scale=prefix[row].mul(beta);
    for k in 1..=exponent+1{let v=if bit==0{if k<p.len(){p[k]}else{K::ZERO}}else{K::ZERO}.add(if bit==0{K::ZERO.sub(p[k-1])}else{p[k-1]});out[row][1+27*i+k-1]=scale.mul(v);}
    prefix[row]=prefix[row].mul(if bit==0{K::ONE.sub(alpha[i])}else{alpha[i]});
   }
  }
 }
 // Independent source cells: dependent inactive row omitted, balance inactive only.
 let d=out[dep].clone();for row in 0..1024{if row!=dep&&active[row>>4]&(1<<(row&15))==0{for k in 0..271{out[row][k]=out[row][k].sub(d[k]);}}}out
}
pub fn projections(alpha:&[K;10],active:&[u16;64])->Vec<[K;4]>{
 let points=crate::r1_wire::statement_points(alpha);let dep=0;let mut out=vec![[K::ZERO;4];1024];for r in 0..1024{for j in 0..3{out[r][j]=at(&points[j],r);}for j in 0..56{if tau(j)==r{out[r][3]=out[r][3].add(alpha[8+j/28].pow((j%28)as u64));}}}
 let d=out[dep];for r in 1..1024{if active[r>>4]&(1<<(r&15))==0{for j in 0..4{out[r][j]=out[r][j].sub(d[j]);}}}out
}
pub fn column(c:&[K],pr:&[K;4],lane:usize,limb:usize)->Vec<M31>{let beta=hiding::state_only_mask_tower_basis(limb);let mut v=vec![M31::ZERO;N];for k in 0..271{v[4*k..4*k+4].copy_from_slice(&limbs(c[k].mul(beta)));}for j in 0..4{let at=1084+16*(lane-16)+4*j;v[at..at+4].copy_from_slice(&limbs(pr[j].mul(beta)));}v}
}

fn g4_reset(tape:&[[u8;32]]) {
    CONTROL.with(|c|*c.borrow_mut()=Control{tape:tape.to_vec(),replay:true,word:usize::MAX,..Control::default()});
}
fn g4_expand(v:&[M31],n:usize)->Vec<M31>{let mut x=v.to_vec();x.resize(n,M31::ZERO);x}
fn g4_k(v:&[M31])->K{K{c0:CM31{a:v[0],b:v[1]},c1:CM31{a:v[2],b:v[3]}}}
fn g4_o(v:&[M31])->Vec<M31>{let mut x=Vec::new();for (a,b) in [(160,176),(248,252),(300,304)]{x.extend_from_slice(&v[a..b]);}for q in 0..22{x.extend_from_slice(&v[984+120*q..1000+120*q]);}assert_eq!(x.len(),376);x}
fn g4_oid()->Vec<usize>{g4_o(&(0..3680).map(|x|M31(x)).collect::<Vec<_>>()).iter().map(|x|x.0 as usize).collect()}
fn g4_cert(f:&Fixture,s:&BuiltSemantics<ProbeHash>,tape:&[[u8;32]])->Vec<Vec<M31>>{
    g4_reset(tape);let mut p=probe2_compact(f,s);
    let original=p[crate::compact::OFF_FINAL..crate::compact::OFF_OPENINGS].to_vec();
    // Reach every certificate challenge once on the actual public records.
    // Retained older tapes can end at rho, so keep the newly reached suffix too.
    g4_reset(tape);
    let expected=field_limbs(&crate::verifier::candidate::one_tx::final_message_certificate(f.public(),&p,ProbeHash).unwrap());
    let complete=CONTROL.with(|c|c.borrow().tape.clone());
    let mut run=|v:&[u8]|{p[crate::compact::OFF_FINAL..crate::compact::OFF_OPENINGS].copy_from_slice(v);g4_reset(&complete);field_limbs(&crate::verifier::candidate::one_tx::final_message_certificate(f.public(),&p,ProbeHash).unwrap())};
    let mut v=vec![0;2048];assert_eq!(run(&v),vec![M31::ZERO;96]);
    let mut map=Vec::new();for i in 0..512{v[4*i]=1;map.push(run(&v));v[4*i]=0;}
    let flat=field_limbs(&original);let mut got=vec![M31::ZERO;96];for i in 0..512{r6_submul(&mut got,&map[i],flat[i].neg());}assert_eq!(got,expected);
    std::println!("G4_CERT retained_tape_blocks={} complete_tape_blocks={} linear_recomposition_96=true",tape.len(),complete.len());map
}
fn g4_y(lane:usize,h:usize,pr:&[M31],glob:&[E],gamma:E,ids:&[usize],cert:&[Vec<M31>])->Vec<M31>{
    let full=probe2_column(lane,h,pr,&[],glob,gamma);
    let mut v:Vec<_>=ids.iter().map(|&i|full[i]).collect();r6_append_cert(&mut v,cert,432);v
}
fn g4_terminal(f:&Fixture,s:&BuiltSemantics<ProbeHash>)->(Vec<Vec<M31>>,Vec<M31>){
    let mut claims=crate::host_semantic::guard4_fixture::fast_claims(&s.columns,&s.alpha).unwrap();
    for j in 0..3{for l in 16..29{claims[j][l]=K::ZERO;}}
    let val=|cl:&[[K;29];3]|aspis_core::state_only_hiding::state_only_selected_mask_value(&core::array::from_fn(|i|cl[0][i]),&core::array::from_fn(|i|cl[0][16+i]),cl[0][27],&s.alpha).add(s.challenges.eta.mul(f.public().terminal_qm31(cl,&s.alpha,&s.challenges).unwrap()));
    let base=val(&claims);let mut t=vec![vec![M31::ZERO;3680];4];
    for lane in 16..29{for j in 0..4{let coefficient=if j==3{if lane==28{K::ONE}else{K::ZERO}}else{let mut cl=claims;cl[j][lane]=K::ONE;val(&cl).sub(base)};for h in 0..4{let v=limbs(coefficient.mul(aspis_core::state_only_hiding::state_only_mask_tower_basis(h)));for k in 0..4{t[k][16*(lane-16)+4*j+h]=v[k];}}}}
    let sem=values(&s.bytes);let c=&sem[253..281];let mut running=K::ZERO;for x in c.iter().rev(){running=running.mul(s.alpha[9]).add(*x);}
    (t,limbs(running.sub(base)).to_vec())
}
#[test]
#[ignore]
fn guard4_full_certificate(){
    assert!(!cfg!(debug_assertions));let now=Instant::now();
    let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let label=std::env::var("G4_LABEL").unwrap();let out=std::env::var("G4_OUT").unwrap();
    let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|x|x.try_into().unwrap()).collect();
    let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let mut s=probe2_semantic(&f,[(fc%8+1)as u8;32]);
    let cert=g4_cert(&f,&s,&tape);
    let forced=std::env::var("G4_FORCE").unwrap_or_default();
    if forced=="half67"{s.alpha[6]=K::from_m31(M31(1<<30));s.alpha[7]=s.alpha[6];}
    if forced=="zero6"{s.alpha[6]=K::ZERO;}
    if forced=="base8"{s.alpha[8]=K::from_m31(s.alpha[8].c0.a);}
    if forced=="zero9"{s.alpha[9]=K::ZERO;}
    let held=super::guard3::round_guard3(&s.alpha);std::println!("G4_HELD label={label} leading1272={held}");
    g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);let ids=r6_ids();
    let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();assert_eq!(active[0]&1,0);
    let mut prs=Vec::new();let mut globals=Vec::new();let mut trace=R6Basis::new(1448);
    for r in 0..1024{let mut u=[M31::ZERO;1024];u[r]=M31::ONE;let c=Variant::S2.coefficients(&u);let pr=projection(&u,&s,&geo.queries);let glob=probe2_global(&c.map(E::from_m31),&geo);let mut v=pr.clone();for e in &glob{v.extend(field_limbs(&e.to_le_bytes()));}assert_eq!(v.len(),1448);prs.push(pr);globals.push(glob);}
    // Corrected X: each trace lane has zero copy-inactive sum. Row 0 is
    // a public inactive dependent coordinate; all other rows give a basis.
    for r in 1..1024 {
        let mut v=prs[r].clone();
        for e in &globals[r]{v.extend(field_limbs(&e.to_le_bytes()));}
        if active[r>>4]&(1<<(r&15))==0 {
            let mut dep=prs[0].clone();
            for e in &globals[0]{dep.extend(field_limbs(&e.to_le_bytes()));}
            for j in 0..1448{v[j]=v[j].sub(dep[j]);}
        }
        trace.insert(v);
    }
    let jrank=trace.rows[..112].iter().filter(|x|x.is_some()).count();if forced.is_empty(){assert_eq!(jrank,112);}
    std::println!("G4_GEOMETRY label={label} J_lane=112x1023 J_lane_rank={jrank} trace_joint_rank={} seconds={:.3}",trace.rank,now.elapsed().as_secs_f64());
    let pr=rank5_public::projections(&s.alpha,&active);let mut joint=R6Basis::new(4764);let mut count=0;
    for lane in (16..26).chain([27,28]){let cs=rank5_public::coefficients(&s.alpha,&active,lane);for r in 1..1024{let ia=active[r>>4]&(1<<(r&15))==0;for h in 0..if lane<26{1}else{4}{let p=rank5_public::column(&cs[r],&pr[r],lane,h);let mut y=g4_y(lane,h,&prs[r],&globals[r],geo.gamma,&ids,&cert);if ia{let d=g4_y(lane,h,&prs[0],&globals[0],geo.gamma,&ids,&cert);for j in 0..3680{y[j]=y[j].sub(d[j]);}}let mut v=p[..1084].to_vec();v.extend(y);joint.insert(v);count+=1;}}
        std::println!("G4_JOINT label={label} lane={lane} columns={count} rank={} seconds={:.3}",joint.rank,now.elapsed().as_secs_f64());}
    assert_eq!(count,18414);let erank=joint.rows[..1084].iter().filter(|x|x.is_some()).count();let a=joint.suffix();let mut d0=R6Basis::new(3680);
    for r in joint.rows.iter().flatten(){d0.insert(g4_expand(&r[1084..],3680));}
    std::println!("G4_A label={label} E=1084x18414 E_rank={erank} ELz=4764x18414 ELz_rank={} A=3680x17330 A_rank={} D0_Lz_rank={} seconds={:.3}",joint.rank,a.rank,d0.rank,now.elapsed().as_secs_f64());
    let mut c=R6Basis::new(376);let mut c25=R6Basis::new(16);let mut hcols=0;
    for r in 1..1024{let ia=active[r>>4]&(1<<(r&15))==0;for h in 0..4{let mut y=g4_y(26,h,&prs[r],&globals[r],geo.gamma,&ids,&cert);if ia{let d=g4_y(26,h,&prs[0],&globals[0],geo.gamma,&ids,&cert);for j in 0..3680{y[j]=y[j].sub(d[j]);}c.insert(g4_o(&y));c25.insert(y[160..176].to_vec());hcols+=1;}d0.insert(y);}}
    std::println!("G4_D0_H label={label} rank={} C=376x{hcols} C_rank={} C25=16x{hcols} C25_rank={} seconds={:.3}",d0.rank,c.rank,c25.rank,now.elapsed().as_secs_f64());
    // Per-lane elimination of J is exact: distinct trace lanes have disjoint J coordinates.
    for lane in 0..16{for b in trace.rows[112..].iter().flatten(){let v=g4_expand(b,1448);let scale=geo.gamma.pow(lane as u64);let global:Vec<E>=v[112..].chunks_exact(8).map(|w|E::from_le_bytes(&w.iter().flat_map(|x|x.0.to_le_bytes()).collect::<Vec<_>>()).unwrap().mul(scale)).collect();let mut y=vec![M31::ZERO;3584];let mut flat=Vec::new();for x in global{flat.extend(field_limbs(&x.to_le_bytes()));}for (j,&i) in ids.iter().enumerate(){if i>=5164{y[j]=flat[i-5164];}}r6_append_cert(&mut y,&cert,432);d0.insert(y);}}
    let mut vpub=R6Basis::new(3680);let mut vrows=Vec::new();for i in 0..3680{if d0.rows[i].is_none(){let d=d0.dual(i);assert!(d0.rows.iter().flatten().all(|b|probe2_dot(&d[..b.len()],b)==M31::ZERO));vpub.insert(d.clone());vrows.push(d);}}
    let v0rank=vpub.rank;let (terminal,rhs)=g4_terminal(&f,&s);for t in &terminal{vpub.insert(t.clone());vrows.push(t.clone());}
    let mut zero=s.columns.clone();for lane in 16..29{zero[lane].fill(K::ZERO);}let full=probe2_linear_columns(&zero,&s,&geo);let mut xe:Vec<_>=ids.iter().map(|&i|full[i]).collect();r6_append_cert(&mut xe,&cert,432);
    let full=probe2_linear_columns(&s.columns,&s,&geo);let mut actual:Vec<_>=ids.iter().map(|&i|full[i]).collect();r6_append_cert(&mut actual,&cert,432);
    let mut vrhs:Vec<_>=vrows[..vrows.len()-4].iter().map(|v|probe2_dot(v,&xe)).collect();vrhs.extend(rhs);let consistent=vrows.iter().zip(&vrhs).all(|(v,b)|probe2_dot(v,&actual)==*b);
    let va=a.rows.iter().flatten().all(|b|vrows.iter().all(|v|probe2_dot(&v[..b.len()],b)==M31::ZERO));let oa=a.rows.iter().flatten().all(|b|g4_o(&g4_expand(b,3680)).iter().all(|x|*x==M31::ZERO));
    if label=="retained-0" {
        let old=std::env::var("G4_OLD").unwrap();
        let read=|name:&str| -> Vec<M31> {std::fs::read(format!("{old}/retained-0.{name}.m31")).unwrap().chunks_exact(4).map(|b|M31(u32::from_le_bytes(b.try_into().unwrap()))).collect()};
        let w=read("W0-outside-A");let d=read("A-separator");
        let violations:Vec<_>=vrows.iter().enumerate().filter(|(_,v)|probe2_dot(v,&w)!=M31::ZERO).map(|(i,_)|i).collect();
        let in_rows=vpub.residual(d).iter().all(|x|*x==M31::ZERO);
        std::println!("G4_OLD label={label} w_Vpub_violations={violations:?} separator_in_Vpub_rows={in_rows}");
        assert!(!violations.is_empty());assert!(in_rows);
    }
    let mut vo=vpub.clone();for i in g4_oid(){let mut e=vec![M31::ZERO;3680];e[i]=M31::ONE;vo.insert(e);}
    let mut ow=R6Basis::new(376);for i in 0..3680{if vpub.rows[i].is_none(){ow.insert(g4_o(&vpub.dual(i)));}}
    let mut joined=c.clone();for b in ow.rows.iter().flatten(){joined.insert(g4_expand(b,376));}
    let i=va&&oa&&a.rank+vo.rank==3680;let ii=joined.rank==c.rank&&c.rank==ow.rank;
    std::println!("G4_RESULT label={label} D0=3680x37082 D0_rank={} V0={}x3680 V0_rank={v0rank} Vpub={}x3680 Vpub_rank={} W_dim={} VO_rank={} W0_dim={} A_rank={} VA_zero={va} OA_zero={oa} OW_rank={} C_rank={} C_OW_rank={} S_nonempty={consistent} condition_i={i} condition_ii={ii} held={held} seconds={:.3}",d0.rank,v0rank,vrows.len(),vpub.rank,3680-vpub.rank,vo.rank,3680-vo.rank,a.rank,ow.rank,c.rank,joined.rank,now.elapsed().as_secs_f64());
    std::fs::write(format!("{out}/{label}.result"),format!("i={i} ii={ii} consistent={consistent} held={held}\n")).unwrap();
    // Retain a failed containment witness and a public rowspace separator for diagnosis.
    if !i{for q in 0..3680{if vo.rows[q].is_none(){let w=vo.dual(q);if a.residual(w.clone()).iter().any(|x|*x!=M31::ZERO){assert!(vrows.iter().all(|v|probe2_dot(v,&w)==M31::ZERO));assert!(g4_o(&w).iter().all(|x|*x==M31::ZERO));r6_save(&format!("{out}/{label}.W0-outside-A.m31"),&w);let res=a.residual(w.clone());let at=res.iter().position(|x|*x!=M31::ZERO).unwrap();let sep=a.dual(at);assert!(a.rows.iter().flatten().all(|v|probe2_dot(&sep[..v.len()],v)==M31::ZERO));assert_ne!(probe2_dot(&sep,&w),M31::ZERO);r6_save(&format!("{out}/{label}.A-separator.m31"),&sep);std::println!("G4_FAILURE label={label} W0_witness=true A_separator_gap={} residual_index={at}",probe2_dot(&sep,&w).0);break;}}}}
    if forced.is_empty(){assert!(consistent);assert!(i&&ii,"public certificate failed on honest fixture {label}");assert!(held);}else{
        let small=held && g4_decomposed(&s,&geo);
        std::println!("G4_FORCED mode={forced} full_i={i} full_ii={ii} held={held} small={small}");
        if !i || !ii{assert!(!small);}
    }
}
#[derive(Clone)]
struct G4KBasis{rows:Vec<Option<Vec<K>>>,rank:usize}
impl G4KBasis{
 fn new(n:usize)->Self{Self{rows:vec![None;n],rank:0}}
 fn insert(&mut self,mut v:Vec<K>){let mut end=v.iter().rposition(|x|*x!=K::ZERO).map_or(0,|i|i+1);for i in 0..v.len(){if i>=end{break}let x=v[i];if x==K::ZERO{continue}if let Some(b)=&self.rows[i]{end=end.max(b.len());for j in i..b.len(){v[j]=v[j].sub(x.mul(b[j]));}}else{let iv=x.inv();for j in i..end{v[j]=v[j].mul(iv);}v.truncate(end);self.rows[i]=Some(v);self.rank+=1;break}}}
}
#[test]
#[ignore]
fn guard4_blocks(){
 let now=Instant::now();let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|b|b.try_into().unwrap()).collect();
 let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let s=probe2_semantic(&f,[(fc%8+1)as u8;32]);g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
 let mut physical=Vec::new();for r in 0..1024{let mut u=[M31::ZERO;1024];u[r]=M31::ONE;let pr=projection(&u,&s,&geo.queries);let mut p:Vec<K>=pr[..24].chunks_exact(4).map(g4_k).collect();p.extend(pr[24..].iter().map(|x|K::from_m31(*x)));let c=Variant::S2.coefficients(&u);for v in probe2_global(&c.map(E::from_m31),&geo){p.push(v.c0());p.push(v.c1());}assert_eq!(p.len(),428);physical.push(p);}
 for lane in [27,28]{let cs=rank5_public::coefficients(&s.alpha,&active,lane);let mut basis=G4KBasis::new(699);for r in 1..1024{let mut v=physical[r].clone();if active[r>>4]&(1<<(r&15))==0{for j in 0..428{v[j]=v[j].sub(physical[0][j]);}}v.extend(&cs[r]);basis.insert(v);}
 let prefix=basis.rows[..428].iter().filter(|b|b.is_some()).count();std::println!("G4_BLOCK lane={lane} physical_K_rank={prefix} semantic_conditional_K_rank={} joint_K_rank={} seconds={:.3}",basis.rank-prefix,basis.rank,now.elapsed().as_secs_f64());}
}
#[test]
#[ignore]
fn guard4_compensated(){
 let now=Instant::now();let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|b|b.try_into().unwrap()).collect();let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let s=probe2_semantic(&f,[(fc%8+1)as u8;32]);g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
 let cg=rank5_public::coefficients(&s.alpha,&active,27);let cd=rank5_public::coefficients(&s.alpha,&active,28);let g=geo.gamma.pow(27);let d=geo.gamma.pow(28);let det=g.c0().mul(d.c1()).sub(g.c1().mul(d.c0()));assert_ne!(det,K::ZERO);let iv=det.inv();
 let mut prs=Vec::new();for r in 0..1024{let mut u=[M31::ZERO;1024];u[r]=M31::ONE;prs.push(projection(&u,&s,&geo.queries));}let mut result=R6Basis::new(1084);
 for lane in 16..26{let cs=rank5_public::coefficients(&s.alpha,&active,lane);let z=geo.gamma.pow(lane as u64);let a=z.c0().mul(d.c1()).sub(z.c1().mul(d.c0())).mul(iv);let b=g.c0().mul(z.c1()).sub(g.c1().mul(z.c0())).mul(iv);assert_eq!(g.mul_qm31(a).add(d.mul_qm31(b)),z);
 let mut loc=R6Basis::new(1196);let mut kernels=0;for r in 1..1024{let mut v=prs[r].clone();if active[r>>4]&(1<<(r&15))==0{for j in 0..112{v[j]=v[j].sub(prs[0][j]);}}for j in 0..271{v.extend(limbs(cs[r][j].sub(a.mul(cg[r][j])).sub(b.mul(cd[r][j]))));}if let Some(at)=loc.insert(v){if at>=112{result.insert(g4_expand(&loc.rows[at].as_ref().unwrap()[112..],1084));kernels+=1;}}}
 std::println!("G4_COMP lane={lane} own_rank={} local_conditional={} combined_semantic={} seconds={:.3}",loc.rows[..112].iter().filter(|b|b.is_some()).count(),kernels,result.rank,now.elapsed().as_secs_f64());if result.rank==1080{break}}
 assert_eq!(result.rank,1080);
}
struct G4EBasis{rows:Vec<Option<Vec<E>>>,rank:usize}
impl G4EBasis{
 fn new(n:usize)->Self{Self{rows:vec![None;n],rank:0}}
 fn insert(&mut self,mut v:Vec<E>)->bool{let mut end=v.iter().rposition(|x|*x!=E::ZERO).map_or(0,|i|i+1);for i in 0..v.len(){if i>=end{break}let x=v[i];if x==E::ZERO{continue}if let Some(b)=&self.rows[i]{end=end.max(b.len());for j in i..b.len(){v[j]=v[j].sub(x.mul(b[j]));}}else{let iv=x.try_inv().unwrap();for j in i..end{v[j]=v[j].mul(iv);}v.truncate(end);self.rows[i]=Some(v);self.rank+=1;return true}}false}
}
fn g4_own_k(pr:&[M31])->Vec<K>{let mut v:Vec<_>=pr[..24].chunks_exact(4).map(g4_k).collect();v.extend(pr[24..].iter().map(|x|K::from_m31(*x)));v}
fn g4_global_fast(row:usize,geo:&Probe2Geo,w1:&[E],fb:&[Vec<M31>])->Vec<E>{
 let j=(0..1024).find(|&j|Variant::S2.row(j)==row).unwrap();let mut out=vec![E::ZERO;167];out[0]=E::from_qm31(geo.w.raw(0,j));let a0=geo.a0.pow((j%4)as u64);for t in 0..4{out[1+j%4+PERM[t]]=geo.weights[4*(j/4)+t].mul_m31(crate::weights::QUARTER);out[8+(j/4)%4+PERM[t]]=w1[4*(j/16)+t].mul(a0).mul_m31(crate::weights::QUARTER);}out[15+j/16]=a0.mul(geo.a1.pow(((j/4)%4)as u64));for i in 0..88{out[79+i]=a0.mul_m31(fb[i][j/4]);}out
}
fn g4_fold_bases(queries:&[u32;22])->Vec<Vec<M31>>{
 let mut out=Vec::new();for q in queries{for s in 0..4{let j=4*(*q as usize/4)+s;let mut v=vec![M31::ZERO;256];v[0]=M31::ONE;let mut n=1;let mut node=crate::fast_domain::line_node(r0::domain::FibreIndex::new(j).unwrap());while n<256{for k in 0..n{v[n+k]=v[k].mul(node);}node=node.mul(node).double().sub(M31::ONE);n*=2;}out.push(v);}}out
}
#[test]
#[ignore]
fn guard4_schedule(){
 let now=Instant::now();let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let out=std::env::var("G4_OUT").unwrap();let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|b|b.try_into().unwrap()).collect();let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let s=probe2_semantic(&f,[(fc%8+1)as u8;32]);g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
 let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,&geo.w,7);guard_query_columns(&mut raw,&s.alpha,&geo.queries).unwrap();for row in [0,1,57,811,1023]{let mut u=[M31::ZERO;1024];u[row]=M31::ONE;assert_eq!(raw[row].to_vec(),projection(&u,&s,&geo.queries));}
 let balanced=|r:usize|{let mut v=raw[r].to_vec();if active[r>>4]&(1<<(r&15))==0{for j in 0..112{v[j]=v[j].sub(raw[0][j]);}}v};
 let mut own=R6Basis::new(112);let mut owncols=Vec::new();for r in 1..1024{if own.insert(balanced(r)).is_some(){owncols.push(r as u32);}if own.rank==112{break}}assert_eq!(own.rank,112);r6_save(&format!("{out}/own.cols"),&owncols.iter().map(|x|M31(*x)).collect::<Vec<_>>());
 let cg=rank5_public::coefficients(&s.alpha,&active,27);let cd=rank5_public::coefficients(&s.alpha,&active,28);let g=geo.gamma.pow(27);let d=geo.gamma.pow(28);let iv=g.c0().mul(d.c1()).sub(g.c1().mul(d.c0())).inv();let mut result=R6Basis::new(1084);let mut semcols=Vec::new();
 for lane in 16..26{let cs=rank5_public::coefficients(&s.alpha,&active,lane);let z=geo.gamma.pow(lane as u64);let a=z.c0().mul(d.c1()).sub(z.c1().mul(d.c0())).mul(iv);let b=g.c0().mul(z.c1()).sub(g.c1().mul(z.c0())).mul(iv);let col=|r:usize|{let mut v=balanced(r);for j in 0..271{v.extend(limbs(cs[r][j].sub(a.mul(cg[r][j])).sub(b.mul(cd[r][j]))));}v};let mut loc=R6Basis::new(1196);for &r in &owncols{assert!(loc.insert(col(r as usize)).unwrap()<112);}
 for r in 1..1024{let mut v=col(r);loc.reduce(&mut v,112);assert!(v[..112].iter().all(|x|*x==M31::ZERO));if result.insert(v[112..].to_vec()).is_some(){semcols.push(M31(((lane-16)<<10|r)as u32));}if result.rank==1080{break}}std::println!("G4_SCHEDULE lane={lane} semantic_rank={} seconds={:.3}",result.rank,now.elapsed().as_secs_f64());if result.rank==1080{break}}
 assert_eq!(result.rank,1080);r6_save(&format!("{out}/semantic.cols"),&semcols);
 let mut h=G4KBasis::new(94);let mut hc=Vec::new();for r in 1..1024{if active[r>>4]&(1<<(r&15))==0{let before=h.rank;h.insert(g4_own_k(&balanced(r)));if h.rank>before{hc.push(M31(r as u32));}if h.rank==94{break}}}assert_eq!(h.rank,94);r6_save(&format!("{out}/padding.cols"),&hc);
 let fb=g4_fold_bases(&geo.queries);let w1=fold(&geo.weights,geo.a0,true);let dep=g4_global_fast(0,&geo,&w1,&fb);let mut q=G4EBasis::new(261);let mut qc=Vec::new();for r in 1..1024{let mut global=g4_global_fast(r,&geo,&w1,&fb);if [1,57,811,1023].contains(&r){let mut u=[M31::ZERO;1024];u[r]=M31::ONE;assert_eq!(global,probe2_global(&Variant::S2.coefficients(&u).map(E::from_m31),&geo));}if active[r>>4]&(1<<(r&15))==0{for j in 0..167{global[j]=global[j].sub(dep[j]);}}let mut v:Vec<_>=g4_own_k(&balanced(r)).iter().map(|x|E::from_qm31(*x)).collect();v.extend(global);if q.insert(v){qc.push(M31(r as u32));}if q.rank==213{break}}
 assert_eq!(q.rank,213);r6_save(&format!("{out}/aggregate.cols"),&qc);let qr:Vec<_>=q.rows.iter().enumerate().filter(|(_,v)|v.is_some()).map(|(i,_)|M31(i as u32)).collect();r6_save(&format!("{out}/aggregate.rows"),&qr);std::println!("G4_SCHEDULE_RESULT own_F=112 padding_K=94 aggregate_E=213 semantic_F=1080 seconds={:.3}",now.elapsed().as_secs_f64());
}
fn g4_schedule_read(name:&str)->Vec<usize>{std::fs::read(format!("{}/{}",std::env::var("G4_SCHEDULE").unwrap(),name)).unwrap().chunks_exact(4).map(|b|u32::from_le_bytes(b.try_into().unwrap())as usize).collect()}
fn g4_decomposed(s:&BuiltSemantics<ProbeHash>,geo:&Probe2Geo)->bool{
 let now=Instant::now();let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,&geo.w,7);if guard_query_columns(&mut raw,&s.alpha,&geo.queries).is_err(){return false}let balanced=|r:usize|{let mut v=raw[r].to_vec();if active[r>>4]&(1<<(r&15))==0{for j in 0..112{v[j]=v[j].sub(raw[0][j]);}}v};
 let owncols=g4_schedule_read("own.cols");let semcols=g4_schedule_read("semantic.cols");let padcols=g4_schedule_read("padding.cols");let qcols=g4_schedule_read("aggregate.cols");let qrows=g4_schedule_read("aggregate.rows");
 let mut own=R6Basis::new(112);for &r in &owncols{own.insert(balanced(r));}if own.rank!=112{return false}
 let mut h=G4KBasis::new(94);for &r in &padcols{h.insert(g4_own_k(&balanced(r)));}if h.rank!=94{return false}std::println!("G4_SMALL own_padding seconds={:.3}",now.elapsed().as_secs_f64());
 let fb=g4_fold_bases(&geo.queries);let w1=fold(&geo.weights,geo.a0,true);let dep=g4_global_fast(0,geo,&w1,&fb);let mut q=G4EBasis::new(261);for r in 1..1024{let mut global=g4_global_fast(r,geo,&w1,&fb);if active[r>>4]&(1<<(r&15))==0{for j in 0..167{global[j]=global[j].sub(dep[j]);}}let mut v:Vec<_>=g4_own_k(&balanced(r)).iter().map(|x|E::from_qm31(*x)).collect();v.extend(global);q.insert(v);if q.rank==213{break}}if q.rank!=213{return false}std::println!("G4_SMALL aggregate seconds={:.3}",now.elapsed().as_secs_f64());
 let cg=rank5_public::coefficients(&s.alpha,&active,27);let cd=rank5_public::coefficients(&s.alpha,&active,28);let g=geo.gamma.pow(27);let d=geo.gamma.pow(28);let det=g.c0().mul(d.c1()).sub(g.c1().mul(d.c0()));if det==K::ZERO{return false}let iv=det.inv();let mut result=R6Basis::new(1084);
 for lane in 16..26{if !semcols.iter().any(|&x|(x>>10)+16==lane){continue}let cs=rank5_public::coefficients(&s.alpha,&active,lane);let z=geo.gamma.pow(lane as u64);let a=z.c0().mul(d.c1()).sub(z.c1().mul(d.c0())).mul(iv);let b=g.c0().mul(z.c1()).sub(g.c1().mul(z.c0())).mul(iv);let col=|r:usize|{let mut v=balanced(r);for j in 0..271{v.extend(limbs(cs[r][j].sub(a.mul(cg[r][j])).sub(b.mul(cd[r][j]))));}v};let mut loc=R6Basis::new(1196);for &r in &owncols{if loc.insert(col(r)).map_or(true,|p|p>=112){return false}}
 for &x in &semcols{if (x>>10)+16==lane{let mut v=col(x&1023);loc.reduce(&mut v,112);assert!(v[..112].iter().all(|x|*x==M31::ZERO));if result.insert(v[112..].to_vec()).is_none(){return false}}}}
 std::println!("G4_SMALL_RESULT semantic={} seconds={:.3}",result.rank,now.elapsed().as_secs_f64());result.rank==1080
}
#[test]
#[ignore]
fn guard4_small_fixture(){let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|b|b.try_into().unwrap()).collect();let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let s=probe2_semantic(&f,[(fc%8+1)as u8;32]);g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);assert!(super::guard3::round_guard3(&s.alpha));assert!(g4_decomposed(&s,&geo));}
#[test]
#[ignore]
fn guard4_production_fixture(){let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|b|b.try_into().unwrap()).collect();let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let s=probe2_semantic(&f,[(fc%8+1)as u8;32]);g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);let now=Instant::now();let got=super::guard4::check(&geo.w,&s.alpha,&geo.weights,geo.gamma,geo.a0,geo.a1,&geo.queries);std::println!("G4_PRODUCTION_FIXTURE case={fc} pass={got} seconds={:.6}",now.elapsed().as_secs_f64());assert!(got);super::guard4::compare_aggregate(&geo.w,&s.alpha,&geo.weights,geo.gamma,geo.a0,geo.a1,&geo.queries);}
std::thread_local!{static PIN:RefCell<bool>=const{RefCell::new(false)};static COST:RefCell<Vec<(bool,f64)>>=const{RefCell::new(Vec::new())};}
pub(super) fn use_pin()->bool{PIN.with(|p|*p.borrow())}
pub(super) fn record_cost(pass:bool,secs:f64){super::test_hooks::observe_guard4(pass);COST.with(|v|v.borrow_mut().push((pass,secs)));}
struct G4Check{ch:Option<R1PublicChallenges>}
impl AttemptCheck for G4Check{fn accepted(&mut self,ch:&R1PublicChallenges)->bool{self.ch=Some(ch.clone());true}}
fn g4_ch_bytes(ch:&R1PublicChallenges)->Vec<u8>{let mut v=Vec::new();for a in ch.alpha{let mut b=[0;16];a.write_le_bytes(&mut b);v.extend(b);}for z in ch.z{for a in z{let mut b=[0;16];a.write_le_bytes(&mut b);v.extend(b);}}for a in [ch.gamma,ch.kappa,ch.alpha0,ch.alpha1]{v.extend(a.to_le_bytes());}for u in &ch.queries{v.extend(u.to_le_bytes());}v}
#[test]
#[ignore]
fn guard4_bytes(){
 let f=aspis_prover::r0_fixture::prepare(false);for seed in [1u8,2,3,4]{let pb=f.public().public_bytes().unwrap();let fs=|domain:&[u8]|fixture_secret(HOST_HASH,domain,&[seed;32],&pb,Variant::S2).unwrap();let secret=||StateOnlyAttemptSecrets::deterministic_spend_fixture(fs(b"UNPROVED:R1:fixture-mask-nonce"),fs(b"UNPROVED:R1:fixture-field-entropy"),fs(b"UNPROVED:R1:fixture-leaf-seed"));
 PIN.with(|v|*v.borrow_mut()=true);let mut check=G4Check{ch:None};let pinned=prove_masked_attempt_timed_with_digest(f.public(),&f.compiled,Variant::S2,HostSha256,secret(),&mut InMemoryStateOnlyMaskNonceStore::default(),&mut check);PIN.with(|v|*v.borrow_mut()=false);let mut check=G4Check{ch:None};let current=prove_masked_attempt_timed_with_digest(f.public(),&f.compiled,Variant::S2,HostSha256,secret(),&mut InMemoryStateOnlyMaskNonceStore::default(),&mut check);let (p,_)=pinned.unwrap();let (c,_)=current.unwrap();assert_eq!(p,c,"seed {seed}");std::println!("G4_BYTES seed={seed} bytes={} identity=true",c.len());}
}
#[test]
#[ignore]
fn guard4_fresh(){
 let start:usize=std::env::var("G4_START").unwrap().parse().unwrap();let count:usize=std::env::var("G4_COUNT").unwrap().parse().unwrap();let out=std::env::var("G4_OUT").unwrap();let f=aspis_prover::r0_fixture::prepare(false);let mut store=InMemoryStateOnlyMaskNonceStore::default();let mut entropy=aspis_prover::state_only_entropy::OsEntropy{};let mut refused=0;
 for i in start..start+count{COST.with(|v|v.borrow_mut().clear());let now=Instant::now();let secret=StateOnlyAttemptSecrets::generate_with_entropy(&mut entropy).unwrap();let mut check=G4Check{ch:None};let result=prove_masked_attempt_timed_with_digest(f.public(),&f.compiled,Variant::S2,HostSha256,secret,&mut store,&mut check);let costs=COST.with(|v|v.borrow().clone());if let Some(ch)=check.ch{std::fs::write(format!("{out}/fresh-{i}.public"),g4_ch_bytes(&ch)).unwrap();}if result.is_err(){refused+=1;}std::println!("G4_FRESH index={i} pass={} costs={costs:?} proof_seconds={:.6}",result.is_ok(),now.elapsed().as_secs_f64());assert!(result.is_ok()||matches!(result,Err(Error::Rejected)));}
 std::println!("G4_FRESH_SUMMARY start={start} count={count} refused={refused}");
}
fn g4_aggregate_small(s:&BuiltSemantics<ProbeHash>,geo:&Probe2Geo)->bool{
 let now=Instant::now();let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,&geo.w,7);let fb=g4_fold_bases(&geo.queries);let w1=fold(&geo.weights,geo.a0,true);let mut tail=Vec::new();for j in 0..1024{let row=Variant::S2.row(j);let global=g4_global_fast(row,geo,&w1,&fb);let mut t=vec![global[0]];for p in raw[row][..24].chunks_exact(4){t.push(E::from_qm31(g4_k(p)));}t.extend(&global[1..15]);assert_eq!(t.len(),21);tail.push(t);}
 let mut result=G4EBasis::new(21);for family in 0..2{let n=if family==0{256}else{64};for channel in 1..4{let mut basis:Vec<Option<(Vec<M31>,Vec<E>)>>=vec![None;22];for d in 0..n{let (at,dep,scale)=if family==0{(4*d+channel,4*d,geo.a0.pow(channel as u64).neg())}else{(16*d+4*channel,16*d,geo.a1.pow(channel as u64).neg())};let mut t:Vec<E>=(0..21).map(|j|tail[at][j].add(scale.mul(tail[dep][j]))).collect();let mut pr:Vec<_>=(0..22).map(|q|if family==0{fb[4*q+geo.queries[q]as usize%4][d]}else{fb[4*q][4*d]}).collect();for p in 0..22{if let Some((b,c))=&basis[p]{let x=pr[p];for j in p..22{pr[j]=pr[j].sub(x.mul(b[j]));}for j in 0..21{t[j]=t[j].sub(c[j].mul_m31(x));}}}
 if d<22{let p=match pr.iter().position(|x|*x!=M31::ZERO){Some(p)=>p,None=>return false};let iv=pr[p].inv();for x in &mut pr{*x=x.mul(iv);}for x in &mut t{*x=x.mul_m31(iv);}basis[p]=Some((pr,t));}else{assert!(pr.iter().all(|x|*x==M31::ZERO));result.insert(t);if result.rank==18{let nonzero=result.rows[0].is_some();std::println!("G4_AGG_SMALL rank=18 inactive_nonzero={nonzero} seconds={:.6}",now.elapsed().as_secs_f64());return nonzero}}}}}
 std::println!("G4_AGG_SMALL rank={} seconds={:.6}",result.rank,now.elapsed().as_secs_f64());false
}
#[test]
#[ignore]
fn guard4_aggregate_fixture(){let fc:usize=std::env::var("G4_FIXTURE").unwrap().parse().unwrap();let tape:Vec<[u8;32]>=std::fs::read(std::env::var("G4_TAPE").unwrap()).unwrap().chunks_exact(32).map(|b|b.try_into().unwrap()).collect();let f=fixture_pair(fc/16!=0,if(fc/8)%2==0{1}else{7},Some(false));g4_reset(&tape);let s=probe2_semantic(&f,[(fc%8+1)as u8;32]);g4_reset(&tape);CONTROL.with(|c|c.borrow_mut().index=27);let geo=probe2_geo(&s);assert!(g4_aggregate_small(&s,&geo));}
fn g4_decode_ch(b:&[u8])->R1PublicChallenges{assert_eq!(b.len(),440);let alpha=core::array::from_fn(|i|K::from_le_bytes(&b[16*i..16*i+16]).unwrap());let z=core::array::from_fn(|i|core::array::from_fn(|j|K::from_le_bytes(&b[160+32*i+16*j..176+32*i+16*j]).unwrap()));let wide=|i:usize|E::from_le_bytes(&b[224+32*i..256+32*i]).unwrap();R1PublicChallenges{alpha,z,gamma:wide(0),kappa:wide(1),alpha0:wide(2),alpha1:wide(3),queries:b[352..].chunks_exact(4).map(|x|u32::from_le_bytes(x.try_into().unwrap())).collect()}}
fn g4_public_check(ch:&R1PublicChallenges)->bool{let z=ch.z.map(|p|aspis_core::circle::SecureCirclePoint{x:p[0],y:p[1]});let w=Weights::new(Variant::S2,&ch.alpha,&z).unwrap();let weights=w.materialize(ch.kappa).unwrap();super::guard4::check(&w,&ch.alpha,&weights,ch.gamma,ch.alpha0,ch.alpha1,&ch.queries.clone().try_into().unwrap())}
#[test]
#[ignore]
fn guard4_recheck_fresh(){let root=std::env::var("G4_INPUT").unwrap();let mut times=Vec::new();let mut refused=0;for i in 0..100{let ch=g4_decode_ch(&std::fs::read(format!("{root}/fresh-{i}.public")).unwrap());let now=Instant::now();let pass=g4_public_check(&ch);let secs=now.elapsed().as_secs_f64();times.push(secs);refused+=usize::from(!pass);std::println!("G4_RECHECK index={i} pass={pass} seconds={secs:.9}");}times.sort_by(|a,b|a.partial_cmp(b).unwrap());std::println!("G4_RECHECK_SUMMARY count=100 refused={refused} median_seconds={:.9} max_seconds={:.9}",(times[49]+times[50])/2.0,times[99]);}
#[test]
#[ignore]
fn guard4_forced_corpus(){
 let alpha_root=std::env::var("G4_FORCED_INPUTS").unwrap();let result_root=std::env::var("G4_FORCED_RESULTS").unwrap();let geometry_root=std::env::var("G4_INPUT").unwrap();let start:usize=std::env::var("G4_START").unwrap().parse().unwrap();let count:usize=std::env::var("G4_COUNT").unwrap().parse().unwrap();let mut verdicts=alloc::collections::BTreeMap::new();
 for shard in 0..6{for line in std::fs::read_to_string(format!("{result_root}/{shard}.stdout")).unwrap().lines(){let words:Vec<_>=line.split_whitespace().collect();if words.len()==3 && words[0]=="DIFFERENTIAL"{verdicts.insert(alloc::string::String::from(words[1]),words[2]=="pass=true");}}}
 let mut held_refuse=0;let mut new_refuse=0;let mut pass=0;for i in start..start+count{let name=if i<32{format!("retained-{i}")}else{format!("fresh-{}",i-32)};let bytes=std::fs::read(format!("{alpha_root}/{name}.alpha")).unwrap();let alpha:[K;10]=core::array::from_fn(|j|K::from_le_bytes(&bytes[16*j..16*j+16]).unwrap());let base=g4_decode_ch(&std::fs::read(format!("{geometry_root}/fresh-{}.public",i%100)).unwrap());
 for case in 0..41{let mut ch=base.clone();ch.alpha=alpha;let label=if case==40{ch.alpha[7]=K::ONE.sub(alpha[6]);format!("{name}-sum67")}else{let j=case/4;let mode=case%4;ch.alpha[j]=match mode{0=>K::from_m31(alpha[j].c0.a),1=>K{c0:alpha[j].c0,c1:CM31::ZERO},2=>K::ZERO,_=>K::from_m31(M31(1<<30))};format!("{name}-{mode}-{j}")};let held=*verdicts.get(&label).unwrap();if !held{held_refuse+=1;}else{let got=g4_public_check(&ch);new_refuse+=usize::from(!got);pass+=usize::from(got);std::println!("G4_FORCED_POINT label={label} held=true guard4={got}");}}
 }
 std::println!("G4_FORCED_CORPUS start={start} count={count} forced={} held_refuse={held_refuse} additional_refuse={new_refuse} pass={pass} geometry=fresh_index_mod100",count*41);
}
#[test]
#[ignore]
fn guard4_forced_edges(){let root=std::env::var("G4_INPUT").unwrap();let base=g4_decode_ch(&std::fs::read(format!("{root}/fresh-0.public")).unwrap());let mut ch=base.clone();ch.gamma=E::from_qm31(ch.gamma.c0());assert!(!g4_public_check(&ch));let mut ch=base.clone();let first=ch.queries[0];ch.queries.fill(first);assert!(!g4_public_check(&ch));let mut ch=base;ch.alpha[6]=K::from_m31(M31(1<<30));ch.alpha[7]=ch.alpha[6];assert!(!super::guard3::round_guard3(&ch.alpha));std::println!("G4_FORCED_EDGES gamma_in_K=refuse repeated_queries=refuse half67_held=refuse");}
pub(super) fn semantic_reference(alpha:&[K;10],active:&[u16;64],lane:usize)->Vec<Vec<K>>{rank5_public::coefficients(alpha,active,lane)}

#[test]
#[ignore]
fn guard4_profile(){let root=std::env::var("G4_INPUT").unwrap();for i in 0..4{let ch=g4_decode_ch(&std::fs::read(format!("{root}/fresh-{i}.public")).unwrap());let z=ch.z.map(|p|aspis_core::circle::SecureCirclePoint{x:p[0],y:p[1]});let w=Weights::new(Variant::S2,&ch.alpha,&z).unwrap();let weights=w.materialize(ch.kappa).unwrap();super::guard4::profile(&w,&ch.alpha,&weights,ch.gamma,ch.alpha0,ch.alpha1,&ch.queries.clone().try_into().unwrap());}}

struct G4CoreCheck{ch:Option<R1PublicChallenges>,seconds:f64}
impl AttemptCheck for G4CoreCheck{
 fn accepted(&mut self,ch:&R1PublicChallenges)->bool{
  self.ch=Some(ch.clone());let now=Instant::now();let got=std::panic::catch_unwind(||r1p_verdict_core(ch)).unwrap_or(false);self.seconds+=now.elapsed().as_secs_f64();got
 }
}
#[test]
#[ignore]
fn guard4_fresh_core(){
 let start:usize=std::env::var("G4_START").unwrap().parse().unwrap();let count:usize=std::env::var("G4_COUNT").unwrap().parse().unwrap();let out=std::env::var("G4_OUT").unwrap();let f=aspis_prover::r0_fixture::prepare(false);let mut store=InMemoryStateOnlyMaskNonceStore::default();let mut entropy=aspis_prover::state_only_entropy::OsEntropy{};let mut refused=0;let mut added=Vec::new();let mut fractions=Vec::new();
 test_hooks::clear();
 for i in start..start+count{COST.with(|v|v.borrow_mut().clear());let now=Instant::now();let secret=StateOnlyAttemptSecrets::generate_with_entropy(&mut entropy).unwrap();let mut check=G4CoreCheck{ch:None,seconds:0.0};let result=prove_masked_attempt_timed_with_digest(f.public(),&f.compiled,Variant::S2,HostSha256,secret,&mut store,&mut check);let total=now.elapsed().as_secs_f64();let costs=COST.with(|v|v.borrow().clone());let extra: f64=costs.iter().map(|(_,s)|s).sum();added.push(extra);fractions.push(extra/(total-extra));if let Some(ch)=check.ch{std::fs::write(format!("{out}/core-{i}.public"),g4_ch_bytes(&ch)).unwrap();}if result.is_err(){refused+=1;}std::println!("G4_CORE_FRESH index={i} pass={} costs={costs:?} checker_seconds={:.9} proof_seconds={total:.9} added_fraction={:.9}",result.is_ok(),check.seconds,extra/(total-extra));assert!(result.is_ok()||matches!(result,Err(Error::Rejected)));}
 added.sort_by(|a,b|a.partial_cmp(b).unwrap());fractions.sort_by(|a,b|a.partial_cmp(b).unwrap());let mid=count/2;let median=if count%2==0{(added[mid-1]+added[mid])/2.0}else{added[mid]};let frac=if count%2==0{(fractions[mid-1]+fractions[mid])/2.0}else{fractions[mid]};std::println!("G4_CORE_SUMMARY start={start} count={count} refused={refused} median_seconds={median:.9} max_seconds={:.9} median_fraction={frac:.9} max_fraction={:.9}",added[count-1],fractions[count-1]);
}

#[test]
fn pin3_full_withdrawal_zero_change_proof() {
    let fixture = fixture_pair_with_change(true, 61, None, 0);
    let public_bytes = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap();
    let start = Instant::now();
    let (proof, _) = prove_masked_fixture(fixture.public(), &fixture.compiled, Variant::S2, HOST_HASH, &[19;32]).unwrap();
    let checkpoint = crate::verifier::tx1(fixture.public(), &public_bytes, &proof, crate::verifier::SPLIT, aspis_core::digest::LegacyHashFn(HOST_HASH), None).unwrap();
    crate::verifier::tx2(&public_bytes, &proof, &checkpoint, aspis_core::digest::LegacyHashFn(HOST_HASH), None).unwrap();
    crate::dense::verify(fixture.public(), &proof, HOST_HASH).unwrap();
    std::eprintln!("pin3 full withdrawal proof and local checks wall_seconds={:.3}", start.elapsed().as_secs_f64());
}
