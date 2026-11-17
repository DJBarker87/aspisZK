# Round 19 compiled native witness

This standalone harness links unchanged pinned Rust. It does not patch Rust, the emission, Aeneas or any library. The reference model oracle trace uses the existing row/selector/merged-slot definitions; its concrete evaluation is computational evidence, not a whole-run kernel theorem. The source result is obtained twice, including after freezing each total oracle.

## Cargo.toml

```toml
[package]
name = "campaign19-witness"
version = "0.1.0"
edition = "2021"
[workspace]
[dependencies]
aspis-core = { path = "/home/dombarker/project-offloads/future-version-20261111/lead/src-cand-ad4956469732/crates/aspis-core", features = ["r0"] }
aspis-statement = { path = "/home/dombarker/project-offloads/future-version-20261111/lead/src-cand-ad4956469732/crates/aspis-statement", features = ["r0", "pool-v1-kernel"] }
aspis-r1-cost-probe = { path = "/home/dombarker/project-offloads/future-version-20261111/lead/src-cand-ad4956469732/crates/aspis-r1-cost-probe", features = ["aspis"] }
sha2 = "0.10.8"
serde_json = "1.0.145"
[[bin]]
name = "campaign19-witness"
path = "main.rs"
```

## main.rs

```rust
use std::{cell::RefCell,collections::{BTreeMap,BTreeSet},fs};
use aspis_core::{Digest32,field::WideExact as E};
use aspis_r1_cost_probe::{compact as c,verifier::{self,Prepared,View},transport::Variant};
use aspis_r1_cost_probe::verifier::candidate::one_tx;
use sha2::{Digest,Sha256};
type Key=Vec<u8>; type Block=[u8;32]; type Trace=Vec<(Key,Block)>;
fn sha(x:&[u8])->Block {Sha256::digest(x).into()}
fn hex(x:&[u8])->String{x.iter().map(|b|format!("{b:02x}")).collect()}
fn field_sample(q:&[u8],a:u64)->Block {
 // P^4 times a key-specific 64-bit integer, plus the desired residue.
 let p4=[1u32,0x7ffffffe,0x80000001,0x0fffffff];
 let h=sha(q);let t=u64::from_le_bytes(h[..8].try_into().unwrap());
 let mut out=[0u8;32];let mut carry=a as u128;
 for i in 0..4 {carry+=(p4[i] as u128)*(t as u128);out[4*i..4*i+4].copy_from_slice(&(carry as u32).to_le_bytes());carry>>=32;}
 out[16..24].copy_from_slice(&(carry as u64).to_le_bytes());out
}
#[derive(Default)] struct Data {table:BTreeMap<Key,Block>,states:BTreeMap<Block,(u8,usize)>,trace:Trace,frozen:bool,bad:bool,claims:Option<Vec<u8>>}
#[derive(Clone,Copy)] struct Oracle<'a>(&'a RefCell<Data>);
impl Digest32 for Oracle<'_> {
 fn digest(&self,parts:&[&[u8]])->Block {
  let q:Vec<u8>=parts.concat();let mut d=self.0.borrow_mut();
  let mut out=d.table.get(&q).copied().unwrap_or_else(||sha(&q));
  if !d.frozen && !d.table.contains_key(&q) {
   if parts.len()==2 && parts[0].len()==32 && parts[1]==[1] {
    if let Some((row,k))=d.states.get(&<[u8;32]>::try_from(parts[0]).unwrap()).copied(){
     if row==31 {for j in 0..8 {let word=(8*k+j) as u32 | (((k+1) as u32)<<18);out[4*j..4*j+4].copy_from_slice(&word.to_le_bytes());}}
     else {out=field_sample(&q,if row>=34 && !d.bad {0}else{1});}
    }
   }
   d.table.insert(q.clone(),out);
  }
  if !d.frozen {
   if parts.len()==4 && parts[1].len()==2 && parts[1][0]==0 && (0xbf..=0xc7).contains(&parts[1][1]) {
    let row=parts[1][1]-0xa0;d.states.insert(out,(row,0));if row==33 {d.claims=Some(parts[3].to_vec());}
   }
   if parts.len()==2 && parts[0].len()==32 && parts[1]==[2] {
    if let Some((31,k))=d.states.get(&<[u8;32]>::try_from(parts[0]).unwrap()).copied(){d.states.insert(out,(31,k+1));}
   }
  }
  d.trace.push((q,out));out
 }
}
fn prep<'a>(proof:&[u8],public:aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public<'_>,h:Oracle<'a>)->Box<Prepared>{
 let mut semantic=vec![0;c::LOGICAL_SEMANTIC];c::expand_semantic(&proof[c::OFF_SEMANTIC..c::OFF_Y1],&mut semantic).unwrap();
 let mut y1=vec![0;c::LOGICAL_Y1];c::expand_values(&proof[c::OFF_Y1..c::OFF_INACTIVE],&mut y1).unwrap();
 let sem=aspis_r1_cost_probe::r1_semantic::verify_unobserved(public,&semantic,h).unwrap();
 let v=View{variant:Variant::S2,semantic:&semantic,y1:&y1,inactive:E::from_le_bytes(&proof[c::OFF_INACTIVE..c::OFF_ROUND0]).unwrap(),round0:&proof[c::OFF_ROUND0..c::OFF_FOLDED_ROOT],folded_root:Some(proof[c::OFF_FOLDED_ROOT..c::OFF_ROUND1].try_into().unwrap()),round1:&proof[c::OFF_ROUND1..c::OFF_FINAL],final_message:&proof[c::OFF_FINAL..c::OFF_OPENINGS],query_bytes:&[]};
 Prepared::new(&sem,&v,h,&mut [E::ZERO;29]).unwrap()
}
fn model_tail(h:Oracle<'_>,p:&Prepared,claim:E)->Trace {
 h.0.borrow_mut().trace.clear();
 let mut t=aspis_r1_cost_probe::transcript::Transcript::resume(h,p.state);
 let mut claims=[0u8;64];claims[..32].copy_from_slice(&claim.to_le_bytes());
 t.scalar_k(33,&claims);for b in 0..6 {t.scalar_k(34+b,&[0u8;64]);}
 // Model terminal: tree 0 fails, so trees 1 and 2 are not reached.
 let leaf=aspis_core::state_only_private_merkle::private_leaf_hash_with_digest(h,aspis_core::r0::merkle::C1_TAG,&[0u8;480],&[0u8;32]);
 let mut idx=[0u32;aspis_r1_cost_probe::multiproof::MAX_MERGED];let mut val=[[0u8;32];aspis_r1_cost_probe::multiproof::MAX_MERGED];
 for i in 0..22 {idx[i]=i as u32;val[i]=if i==0 {leaf} else {aspis_core::state_only_private_merkle::private_leaf_hash_with_digest(h,aspis_core::r0::merkle::C1_TAG,&[0u8;480],&[0u8;32])};}
 let out=aspis_r1_cost_probe::multiproof::verify_counting_merged(h,&p.roots[0],&mut idx,&mut val,22,&vec![0;32*296]);
 assert!(matches!(out,aspis_r1_cost_probe::multiproof::Counted::Done{root_ok:false,..}));
 h.0.borrow().trace.clone()
}
fn main(){
 assert!(!cfg!(debug_assertions));
 let dir=std::env::args().nth(1).unwrap();let original=fs::read(format!("{dir}/fixture.bin")).unwrap();let public=fs::read(format!("{dir}/public.bin")).unwrap();
 let statement=aspis_statement::pool_v1::decode_pool_v1_pair_forest_terminal_statement_v1(&public).unwrap();
 let mut proof=vec![0;one_tx::format::PROOF_BYTES];proof[..c::OFF_FINAL].copy_from_slice(&original[..c::OFF_FINAL]);proof[..8].copy_from_slice(one_tx::format::MAGIC);
 // q0 and q1 are siblings. Opening zero has all-zero folded words;
 // later opening one differs only at slot zero, which q1 does not select.
 proof[c::OFF_OPENINGS+c::OPENING+672..c::OFF_OPENINGS+c::OPENING+704].copy_from_slice(&E::ONE.to_le_bytes());
 let mut ds=Vec::new();let mut ps=Vec::new();let mut prefixes=Vec::new();let mut results=Vec::new();let mut source_logs=Vec::new();
 for bad in [false,true] {
  let d=RefCell::new(Data{bad,..Default::default()});let h=Oracle(&d);
  let p=prep(&proof,statement.semantic_public(),h);assert_eq!(p.queries,core::array::from_fn::<u32,22,_>(|i|i as u32));
  let prefix=d.borrow().trace.clone();d.borrow_mut().trace.clear();
  let result=one_tx::verify_unobserved(statement.semantic_public(),&proof,h);println!("source bad={bad}: {result:?}");
  assert!(matches!((bad,&result),(false,Err(verifier::Error::Merkle))|(true,Err(verifier::Error::Relation))));
  d.borrow_mut().frozen=true;
  // Freeze the total oracle, then re-run the exact unchanged source entry.
  d.borrow_mut().trace.clear();
  let result2=one_tx::verify_unobserved(statement.semantic_public(),&proof,h);assert_eq!(result,result2);source_logs.push(d.borrow().trace.clone());
  results.push(format!("{result:?}"));prefixes.push(prefix);ds.push(d);ps.push(p);
 }
 assert_eq!(prefixes[0],prefixes[1]);
 let claim=verifier::polynomial(&proof[c::OFF_ROUND1..c::OFF_FINAL],ps[0].alpha[1]);
 let nativeclaims=ds[0].borrow().claims.clone().unwrap();assert_eq!(&nativeclaims[..32],&claim.to_le_bytes());assert_ne!(&nativeclaims[32..],&[0u8;32]);
 let mut logs=Vec::new();
 for i in 0..2 {let mut log=prefixes[i].clone();log.extend(model_tail(Oracle(&ds[i]),&ps[i],claim));logs.push(log);}
 assert_eq!(logs[0],logs[1]);
 // Every frozen-oracle difference is absent from the complete model log.
 let keys:BTreeSet<_>=logs[0].iter().map(|(q,_)|q.clone()).collect();
 let mut changed=Vec::new();let a=ds[0].borrow();let b=ds[1].borrow();
 let all:BTreeSet<_>=a.table.keys().chain(b.table.keys()).cloned().collect();
 for q in all {let x=a.table.get(&q).copied().unwrap_or_else(||sha(&q));let y=b.table.get(&q).copied().unwrap_or_else(||sha(&q));if x!=y {assert!(!keys.contains(&q));changed.push(q);}}
 assert!(!changed.is_empty());
 // No equal answer at distinct model addresses and no zero IV answer.
 let mut answers=BTreeMap::new();let mut targets=BTreeSet::new();let mut seen=BTreeSet::new();
 for (q,x) in &logs[0]{
  if !seen.insert(q.clone()){continue;}
  if q.len()==65 && q[0]==0x12 {targets.insert(<Block>::try_from(&q[1..33]).unwrap());targets.insert(<Block>::try_from(&q[33..65]).unwrap());}
  if q.len()>=32 {targets.insert(<Block>::try_from(&q[q.len()-32..]).unwrap());targets.insert(<Block>::try_from(&q[..32]).unwrap());}
  if q.len()>=70 {targets.insert(<Block>::try_from(&q[38..70]).unwrap());}
  assert_ne!(*x,[0;32]);assert!(!targets.contains(x),"parsed target hit at {}",hex(q));
  if let Some(old)=answers.insert(*x,q){assert_eq!(old,q);}
 }
 assert!(logs[0].len()<=1111);
 fs::write(format!("{dir}/witness-proof.bin"),&proof).unwrap();
 let table=|d:&Data|serde_json::Value::Array(d.table.iter().map(|(q,x)|serde_json::json!([hex(q),hex(x)])).collect());
 let trace:Vec<_>=logs[0].iter().map(|(q,x)|serde_json::json!([hex(q),hex(x)])).collect();
 let out=serde_json::json!({"source_results":results,"source_logs":source_logs.iter().map(|tr|tr.iter().map(|(q,x)|serde_json::json!([hex(q),hex(x)])).collect::<Vec<_>>()).collect::<Vec<_>>(),"proof_sha256":hex(&sha(&proof)),"public_sha256":hex(&sha(&public)),"source_claims":hex(&nativeclaims),"model_claims":hex(&[claim.to_le_bytes().as_slice(),&[0u8;32]].concat()),"model_log":trace,"model_verdict":false,"model_log_equal":true,"collision_free":true,"changed_keys":changed.iter().map(|x|hex(x)).collect::<Vec<_>>(),"oracles":[table(&a),table(&b)],"default":"SHA256(concatenated input bytes)"});
 fs::write(format!("{dir}/witness.json"),serde_json::to_vec_pretty(&out).unwrap()).unwrap();
 println!("equal model logs: {} reads; {} distinct addresses; {} off-log changed keys; collision-free; proof {}",logs[0].len(),keys.len(),changed.len(),hex(&sha(&proof)));
}
```

## Cargo.lock

```toml
# This file is automatically @generated by Cargo.
# It is not intended for manual editing.
version = 4

[[package]]
name = "aspis-core"
version = "0.1.0"

[[package]]
name = "aspis-r0-block-writer-copies"
version = "0.0.0"

[[package]]
name = "aspis-r0-poseidon-copy"
version = "0.0.0"

[[package]]
name = "aspis-r0-writer-copies"
version = "0.0.0"

[[package]]
name = "aspis-r1-cost-probe"
version = "0.1.0"
dependencies = [
 "aspis-core",
 "aspis-statement",
]

[[package]]
name = "aspis-statement"
version = "0.1.0"
dependencies = [
 "aspis-core",
 "aspis-r0-block-writer-copies",
 "aspis-r0-poseidon-copy",
 "aspis-r0-writer-copies",
]

[[package]]
name = "block-buffer"
version = "0.10.4"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "3078c7629b62d3f0439517fa394996acacc5cbc91c5a20d8c658e77abd503a71"
dependencies = [
 "generic-array",
]

[[package]]
name = "campaign19-witness"
version = "0.1.0"
dependencies = [
 "aspis-core",
 "aspis-r1-cost-probe",
 "aspis-statement",
 "serde_json",
 "sha2",
]

[[package]]
name = "cfg-if"
version = "1.0.5"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "4e7648175b45a9a48536d676f68d918270699102aa8dab5496df06904c914600"

[[package]]
name = "cpufeatures"
version = "0.2.17"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "59ed5838eebb26a2bb2e58f6d5b5316989ae9d08bab10e0e6d103e656d1b0280"
dependencies = [
 "libc",
]

[[package]]
name = "crypto-common"
version = "0.1.7"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "78c8292055d1c1df0cce5d180393dc8cce0abec0a7102adb6c7b1eef6016d60a"
dependencies = [
 "generic-array",
 "typenum",
]

[[package]]
name = "digest"
version = "0.10.7"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "9ed9a281f7bc9b7576e61468ba615a66a5c8cfdff42420a70aa82701a3b1e292"
dependencies = [
 "block-buffer",
 "crypto-common",
]

[[package]]
name = "generic-array"
version = "0.14.7"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "85649ca51fd72272d7821adaf274ad91c288277713d9c18820d8499a7ff69e9a"
dependencies = [
 "typenum",
 "version_check",
]

[[package]]
name = "itoa"
version = "1.0.19"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "3bd1574e617a9a6c1f8f8181bd7e841e1f20e4277607ef28945765188d6284d4"

[[package]]
name = "libc"
version = "0.2.191"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "65cd87c9a6d60536580b316ad985726104730a5151c99845f2490428ef91240a"

[[package]]
name = "memchr"
version = "2.8.3"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "cf8baf1c55e62ffcace7a9f06f4bd9cd3f0c4beb022d3b367256b91b87513d98"

[[package]]
name = "proc-macro2"
version = "1.0.107"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "985e7ec9bb745e6ce6535b544d84d6cd6f7ad8bd711c398938ae983b91a766d9"
dependencies = [
 "unicode-ident",
]

[[package]]
name = "quote"
version = "1.0.47"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "1fbf4db142a473a8d80c26bbf18454ed458bf8d26c8219c331daecfdbd079001"
dependencies = [
 "proc-macro2",
]

[[package]]
name = "serde"
version = "1.0.229"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "4148590afebada386688f18773da617792bf2ef03ffc1e4cbd2b1d45b023e0ba"
dependencies = [
 "serde_core",
]

[[package]]
name = "serde_core"
version = "1.0.229"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "67dca2c9c51e58a4791a4b1ed58308b39c64224d349a935ab5039aa360942a48"
dependencies = [
 "serde_derive",
]

[[package]]
name = "serde_derive"
version = "1.0.229"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "e7a5d71263a5a7d47b41f6b3f06ba276f10cc18b0931f1799f710578e2309348"
dependencies = [
 "proc-macro2",
 "quote",
 "syn",
]

[[package]]
name = "serde_json"
version = "1.0.154"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "e7e9cc8b1b85264074fbcc02a88680c4096b1e47df8f739dceb03bf482f04bd6"
dependencies = [
 "itoa",
 "memchr",
 "serde",
 "serde_core",
 "zmij",
]

[[package]]
name = "sha2"
version = "0.10.9"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "a7507d819769d01a365ab707794a4084392c824f54a7a6a7862f8c3d0892b283"
dependencies = [
 "cfg-if",
 "cpufeatures",
 "digest",
]

[[package]]
name = "syn"
version = "3.0.10"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "4ae9ccbea3a7b0b09443036490c8f34a8b1b760fd345e5c0dae0aac718faea79"
dependencies = [
 "proc-macro2",
 "quote",
 "unicode-ident",
]

[[package]]
name = "typenum"
version = "1.20.1"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "b6f5e870be6c3b371b77fe0ee0bafb859fa4964b4404c27de1d380043c4dda20"

[[package]]
name = "unicode-ident"
version = "1.0.27"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "a2c754d6c33795a1c324727428e5a7dedb5b06195f9890bdbcba760d3e246563"

[[package]]
name = "version_check"
version = "0.9.5"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "0b928f33d975fc6ad9f86c8f283853ad26bdd5b10b7f1542aa2fa15e2289105a"

[[package]]
name = "zmij"
version = "1.0.23"
source = "registry+https://github.com/rust-lang/crates.io-index"
checksum = "29666d0abbfad1e3dc4dcf6144730dd3a3ab225bbbdac83319345b1b44ccfc1b"
```
