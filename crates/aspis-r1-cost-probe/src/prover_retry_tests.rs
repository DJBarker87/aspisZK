//! Unit tests of the D38.3 retry loop (cfg(test), feature `r1p-check`).
//! The forced-verdict hook replaces only the P_R1 verdict; every attempt is a
//! full proving attempt with fresh OS secrets and a durable nonce ledger.
use super::*;
use alloc::{collections::BTreeSet,vec::Vec};
use aspis_core::digest::LegacyHashFn;
use aspis_prover::{r0_fixture::{self,Fixture},state_only_entropy::DurableStateOnlyMaskNonceStore,HOST_HASH};

fn statement_bytes(fixture:&Fixture)->Vec<u8> {
    aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap().to_vec()
}

fn fresh_ledger(label:&str)->std::path::PathBuf {
    let mut nonce=[0u8;16];getrandom::fill(&mut nonce).unwrap();
    let hex:alloc::string::String=nonce.iter().map(|b|alloc::format!("{b:02x}")).collect();
    let dir=std::env::temp_dir().join(alloc::format!("r1p-retry-{label}-{hex}"));
    assert!(!dir.exists());
    dir
}

fn verify_all(fixture:&Fixture,proof:&[u8]) {
    let public_bytes=statement_bytes(fixture);
    let checkpoint=crate::verifier::tx1(fixture.public(),&public_bytes,proof,crate::verifier::SPLIT,LegacyHashFn(HOST_HASH),None).expect("tx1");
    crate::verifier::tx2(&public_bytes,proof,&checkpoint,LegacyHashFn(HOST_HASH),None).expect("tx2");
    crate::verifier::tx2_authenticated(&public_bytes,proof,&checkpoint,LegacyHashFn(HOST_HASH),None).expect("authenticated tx2");
    assert_eq!(proof.len(),crate::verifier::PROOF_BYTES);
    crate::dense::verify(fixture.public(),proof,HOST_HASH).expect("dense verifier");
}

fn distinct<T:Ord+Clone>(v:impl Iterator<Item=T>)->usize { v.collect::<BTreeSet<_>>().len() }

/// Seven forced rejections, then acceptance: the eighth attempt is published,
/// every attempt has fresh secrets and a fresh C1 root, all eight nonces are
/// burned in the durable ledger, and the published proof verifies.
#[test]
fn forced_rejections_then_accept_publish_the_eighth_attempt() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("forced");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::force(&[false,false,false,false,false,false,false,true]);
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger).expect("eighth attempt accepted");
    let attempts=test_hooks::attempts();
    test_hooks::clear();
    assert_eq!(out.attempts,8);
    assert_eq!(attempts.len(),8);
    assert!(attempts.iter().all(|a|a.c1_root.is_some()));
    assert_eq!(attempts.iter().map(|a|a.forced_verdict).collect::<Vec<_>>(),[false,false,false,false,false,false,false,true].map(Some));
    assert_eq!(distinct(attempts.iter().map(|a|a.mask_nonce)),8,"fresh public nonce per attempt");
    assert_eq!(distinct(attempts.iter().map(|a|a.g_digest)),8,"fresh field-mask entropy per attempt");
    assert_eq!(distinct(attempts.iter().map(|a|a.salt_digest)),8,"fresh leaf-salt seed per attempt");
    assert_eq!(distinct(attempts.iter().map(|a|a.c1_root.unwrap())),8,"fresh C1 root per attempt");
    // The published proof carries the eighth attempt's C1 root (first 32 bytes after the header).
    assert_eq!(&out.proof[16..48],&attempts[7].c1_root.unwrap());
    drop(ledger);
    assert_eq!(std::fs::read_dir(&ledger_dir).unwrap().count(),8,"every attempt burned its nonce durably");
    verify_all(&fixture,&out.proof);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// Eight forced rejections: `AttemptsExhausted`, no proof bytes, eight burned nonces.
#[test]
fn eight_rejections_exhaust_and_publish_nothing() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("exhaust");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::force(&[false;9]);
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger);
    let attempts=test_hooks::attempts();
    test_hooks::clear();
    assert!(matches!(out,Err(Error::AttemptsExhausted)));
    assert_eq!(attempts.len(),ATTEMPT_CAP,"the cap is 8: no ninth attempt");
    assert_eq!(distinct(attempts.iter().map(|a|a.c1_root.unwrap())),8);
    drop(ledger);
    assert_eq!(std::fs::read_dir(&ledger_dir).unwrap().count(),8);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// The real extracted-checker path: no hook. The loop publishes a proof that
/// the strict two-transaction verifier and the dense verifier accept.
#[test]
fn real_check_publishes_a_verifying_proof() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("real");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::clear();
    let _=take_check_times();
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger).expect("P_R1 accepted within 8 attempts");
    let times=take_check_times();
    assert_eq!(times.len(),out.attempts,"one P_R1 check per attempt");
    verify_all(&fixture,&out.proof);
    drop(ledger);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// LOG D72.2: on the real checker input of fresh attempts, the extracted
/// round, G-round and G-batched column writers (now wired into the check)
/// equal the columns `convert` takes from z9c's `Lanes`, entry for entry.
#[test]
fn real_check_column_writers_equal_lanes_columns() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("cols");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::clear();
    let _=take_check_times();
    let _=test_hooks::take_challenges();
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger).expect("P_R1 accepted within 8 attempts");
    verify_all(&fixture,&out.proof);
    let chs=test_hooks::take_challenges();
    assert_eq!(chs.len(),out.attempts,"one recorded checker input per attempt");
    for (i,ch) in chs.iter().enumerate() {
        let a=aspis_z4b_probe::p_r1_columns_audit(ch).expect("audit converts");
        std::println!("R1P_COLS_AUDIT attempt={i} round_entries={} round_mismatches={} ground_entries={} ground_mismatches={} gbat_entries={} gbat_mismatches={}",a[0][0],a[0][1],a[1][0],a[1][1],a[2][0],a[2][1]);
        assert!(a.iter().all(|x| x[0]>0 && x[1]==0),"column writers differ from the Lanes columns");
    }
    drop(ledger);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// P_R1 is defined for R1 (= S2) only; the loop refuses other variants.
#[test]
fn retry_loop_refuses_non_r1_variants() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("variant");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    assert!(matches!(prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S1,HOST_HASH,&mut ledger),Err(Error::Semantic)));
    drop(ledger);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

// ---------------------------------------------------------------------------
// LOG D73.4 items 1 and 2: a LogUp pole (Lean `¬ VR1`) and mask exhaustion
// (Lean `exh`) are rejected attempts, as in `realGameP` (R1Z/GamesR1P.lean:184).

/// A pole on attempt 1: the attempt consumes one of the eight, runs no P_R1
/// check, publishes nothing, and attempt 2 (fresh secrets, fresh nonce) is
/// published and verifies.
#[test]
fn pole_on_first_attempt_is_a_rejected_attempt() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("pole1");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::clear();
    test_hooks::force(&[true;8]);
    test_hooks::force_poles(&[1]);
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger).expect("attempt 2 accepted");
    let attempts=test_hooks::attempts();
    test_hooks::clear();
    assert_eq!(out.attempts,2,"the pole consumed attempt 1");
    assert_eq!(attempts.len(),2);
    assert!(attempts[0].pole && attempts[0].c1_root.is_none() && attempts[0].forced_verdict.is_none(),"no P_R1 check on the pole attempt");
    assert!(!attempts[1].pole && attempts[1].forced_verdict==Some(true));
    assert_eq!(distinct(attempts.iter().map(|a|a.mask_nonce)),2,"fresh nonce after a pole");
    assert_eq!(distinct(attempts.iter().map(|a|a.g_digest)),2,"fresh field-mask entropy after a pole");
    assert_eq!(distinct(attempts.iter().map(|a|a.salt_digest)),2,"fresh leaf-salt seed after a pole");
    assert_eq!(&out.proof[16..48],&attempts[1].c1_root.unwrap(),"the published proof is attempt 2's");
    drop(ledger);
    assert_eq!(std::fs::read_dir(&ledger_dir).unwrap().count(),2,"the pole attempt burned its nonce");
    verify_all(&fixture,&out.proof);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// Seven P_R1 rejections, then a pole on attempt 8: `AttemptsExhausted`, no
/// ninth attempt, no proof bytes, eight distinct burned nonces.
#[test]
fn pole_on_eighth_attempt_exhausts_and_publishes_nothing() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("pole8");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::clear();
    test_hooks::force(&[false;7]);
    test_hooks::force_poles(&[8]);
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger);
    let attempts=test_hooks::attempts();
    test_hooks::clear();
    assert!(matches!(out,Err(Error::AttemptsExhausted)),"nothing is published");
    assert_eq!(attempts.len(),ATTEMPT_CAP,"no ninth attempt");
    assert!(attempts[..7].iter().all(|a|!a.pole && a.forced_verdict==Some(false)));
    assert!(attempts[7].pole && attempts[7].forced_verdict.is_none());
    assert_eq!(distinct(attempts.iter().map(|a|a.mask_nonce)),8);
    assert_eq!(distinct(attempts.iter().map(|a|a.g_digest)),8);
    drop(ledger);
    assert_eq!(std::fs::read_dir(&ledger_dir).unwrap().count(),8);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// Mask exhaustion on attempt 1 (forced right after the nonce reservation):
/// a rejected attempt; attempt 2 is published and verifies.
#[test]
fn mask_exhaustion_on_first_attempt_is_a_rejected_attempt() {
    let fixture=r0_fixture::prepare(false);
    let ledger_dir=fresh_ledger("exh1");
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::clear();
    test_hooks::force(&[true;8]);
    test_hooks::force_exhaustion(&[1]);
    let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger).expect("attempt 2 accepted");
    let attempts=test_hooks::attempts();
    test_hooks::clear();
    assert_eq!(out.attempts,2);
    assert_eq!(attempts.len(),2);
    assert!(attempts[0].exhausted && attempts[0].c1_root.is_none());
    assert_eq!(distinct(attempts.iter().map(|a|a.mask_nonce)),2);
    assert_eq!(&out.proof[16..48],&attempts[1].c1_root.unwrap());
    drop(ledger);
    assert_eq!(std::fs::read_dir(&ledger_dir).unwrap().count(),2);
    verify_all(&fixture,&out.proof);
    let _=std::fs::remove_dir_all(&ledger_dir);
}

/// The unforced pole test is Lean's `NoPole`: every slot of every active row,
/// weighted or not. Every value the prover's copy rows hold (weighted or not)
/// is a Lean slot value of the same row and side; a weighted one is also an
/// `ActivePole` of the helper builder; a zero-weight, overwritten or empty
/// slot value is a Lean pole that the weighted-only builder does not see.
fn check_no_pole_on(withdrawal:bool) {
    use aspis_core::field::{M31,CM31,QM31};
    use aspis_statement::{build_copy_logup_helper,LogUpError,pool_v1::{pair_forest_trace::pool_v1_pair_forest_copy_rows_v1,pool_v1_pair_forest_copy_active_row_masks_v1}};
    let fixture=r0_fixture::prepare(withdrawal);
    let append=fixture.public().transition().live_snapshot.next_pair_index;
    let lambda=QM31{c0:CM31::new(M31(1_234_567),M31(7_654_321)),c1:CM31::new(M31(99),M31(101))};
    let rows=pool_v1_pair_forest_copy_rows_v1(&fixture.compiled.trace,append,lambda).unwrap();
    let lean=crate::host_semantic::lean_copy_row_values(&fixture.compiled.trace,lambda).unwrap();
    let masks=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();
    let chi=QM31{c0:CM31::new(M31(31_415_926),M31(27_182_818)),c1:CM31::new(M31(16_180_339),M31(14_142_135))};
    assert!(crate::host_semantic::no_pole(&fixture.compiled,lambda,chi).unwrap(),"a generic chi is not a pole");
    assert!(!crate::host_semantic::no_pole(&fixture.compiled,lambda,QM31::ZERO).unwrap(),"0 is a Lean pole: some active slot is unused");
    let weighted_values:Vec<QM31>=rows.iter().flat_map(|r|r.producer_values.iter().zip(&r.producer_weights).chain(r.consumer_values.iter().zip(&r.consumer_weights))).filter(|(_,w)|**w!=M31::ZERO).map(|(v,_)|*v).collect();
    let (mut lean_slots,mut missed)=(0usize,0usize);
    let mut missed_nonzero:Vec<QM31>=Vec::new();
    for (row,r) in rows.iter().enumerate() {
        let active=masks[row>>4]&(1<<(row&15))!=0;
        if !active {
            assert!(r.producer_weights.iter().chain(&r.consumer_weights).all(|w|*w==M31::ZERO));
            assert!(lean[row].iter().flatten().all(|v|*v==QM31::ZERO));
            continue;
        }
        for (side,rust) in [r.producer_values,r.consumer_values].iter().enumerate() {
            for v in rust { assert!(*v==QM31::ZERO || lean[row][side].contains(v),"row {row} side {side}: a prover row value is a Lean slot value"); }
            for v in &lean[row][side] {
                lean_slots+=1;
                assert!(!crate::host_semantic::no_pole(&fixture.compiled,lambda,*v).unwrap(),"row {row}: every active Lean slot value is a pole");
                if weighted_values.contains(v) {
                    assert!(matches!(build_copy_logup_helper(&rows,*v),Err(LogUpError::ActivePole{..})));
                } else {
                    missed+=1;
                    if *v!=QM31::ZERO && !missed_nonzero.contains(v) { missed_nonzero.push(*v); }
                    assert!(build_copy_logup_helper(&rows,*v).is_ok(),"the weighted-only builder misses this Lean pole");
                }
            }
        }
    }
    std::eprintln!("withdrawal={withdrawal}: active Lean slots {lean_slots}, of which not weighted-builder poles {missed}; distinct nonzero such values {}",missed_nonzero.len());
    assert!(!missed_nonzero.is_empty(),"some zero-weight or overwritten endpoint value is a Lean pole the builder misses");
}

#[test]
fn no_pole_is_lean_no_pole_transfer() { check_no_pole_on(false); }

#[test]
fn no_pole_is_lean_no_pole_withdrawal() { check_no_pole_on(true); }

/// The static slot used by `lean_copy_row_values` (registry order per row and
/// side) is the slot of the generated terminal constants
/// (pair_forest_copy_terminal_constants.rs `COPY_LINKS`, transcribed by the
/// Lean R0P/CopyConstants.lean), link by link and in the same order and tag.
#[test]
fn static_slots_are_the_terminal_constants() {
    use aspis_statement::pool_v1::pair_forest_trace::build_pool_v1_pair_forest_copy_registry_v1;
    let text=include_str!("../../aspis-statement/src/pool_v1/pair_forest_copy_terminal_constants.rs");
    let num=|s:&str,key:&str|->u32 { let i=s.find(key).unwrap()+key.len(); s[i..].trim_start().split(|c:char|!c.is_ascii_digit()).next().unwrap().parse().unwrap() };
    let constants:Vec<(u32,u32,u32,u32,u32)>=text.lines().filter(|l|l.trim_start().starts_with("CompiledPoolV1PairForestLink {")).map(|l|{
        let (p,c)=l.split_at(l.find("consumer:").unwrap());
        (num(l,"tag:"),num(p,"row:"),num(p,"slot:"),num(c,"row:"),num(c,"slot:"))
    }).collect();
    let registry=build_pool_v1_pair_forest_copy_registry_v1().unwrap();
    assert_eq!(constants.len(),registry.len());
    let mut arity=alloc::vec![[0u32;2];1024];
    for (link,(tag,prow,pslot,crow,cslot)) in registry.iter().zip(&constants) {
        assert_eq!(link.tag.0,*tag);
        assert_eq!((u32::from(link.producer.row),u32::from(link.consumer.row)),(*prow,*crow));
        let ps=arity[link.producer.row as usize][0];arity[link.producer.row as usize][0]+=1;
        let cs=arity[link.consumer.row as usize][1];arity[link.consumer.row as usize][1]+=1;
        assert_eq!((ps,cs),(*pslot,*cslot),"link tag {tag}");
    }
    std::eprintln!("{} links: registry-order slots equal the terminal constants",registry.len());
}

// ---------------------------------------------------------------------------
// pv-r3a: `prove_masked_retrying` with the named provider `OsAttemptSecrets` against its body at
// 4e8dec876c7 (the closure handed to `prove_masked_retrying_with`), kept verbatim. The attempt secrets come
// from the OS in both, so proof bytes are not compared; what is compared is everything else the loop does:
// the result (attempt count, audit, proof length, or the error), the number of entered attempts and their
// kind, the number of durable reservations, and the freshness of the nonces.

fn prove_masked_retrying_pinned(
    public:Public<'_>,
    compiled:&PoolV1PairForestMergedC1CompilationV1,
    variant:Variant,
    hash:HashFn,
    nonce_store:&mut DurableStateOnlyMaskNonceStore,
)->Result<RetriedProof,Error> {
    prove_masked_retrying_with(public,compiled,variant,hash,nonce_store,|_|StateOnlyAttemptSecrets::generate().map_err(|_|Error::Entropy))
}

type RetryShape=(Result<(usize,MaskedFixtureAudit,usize),Error>,Vec<(bool,bool,Option<bool>,bool)>,usize,usize);

fn retry_shape(fixture:&Fixture,pinned:bool,variant:Variant,verdicts:&[bool],poles:&[usize],exhaust:&[usize])->RetryShape {
    let ledger_dir=fresh_ledger(if pinned {"r3a-pin"} else {"r3a-new"});
    let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
    test_hooks::clear();
    test_hooks::force(verdicts);
    test_hooks::force_poles(poles);
    test_hooks::force_exhaustion(exhaust);
    let out=if pinned {
        prove_masked_retrying_pinned(fixture.public(),&fixture.compiled,variant,HOST_HASH,&mut ledger)
    } else {
        prove_masked_retrying(fixture.public(),&fixture.compiled,variant,HOST_HASH,&mut ledger)
    };
    let attempts=test_hooks::attempts();
    test_hooks::clear();
    drop(ledger);
    let reserved=std::fs::read_dir(&ledger_dir).unwrap().count();
    let _=std::fs::remove_dir_all(&ledger_dir);
    if let Ok(found)=&out { verify_all(fixture,&found.proof); }
    (
        out.map(|found|(found.attempts,found.audit,found.proof.len())),
        attempts.iter().map(|a|(a.pole,a.exhausted,a.forced_verdict,a.c1_root.is_some())).collect(),
        reserved,
        distinct(attempts.iter().map(|a|a.mask_nonce)),
    )
}

#[test]
fn pv_r3a_prove_masked_retrying_matches_pinned() {
    let fixture=r0_fixture::prepare(false);
    let cases:[(Variant,&[bool],&[usize],&[usize],usize);6]=[
        (Variant::S2,&[true],&[],&[],1),
        (Variant::S2,&[false,true],&[],&[],2),
        (Variant::S2,&[false;9],&[],&[],8),
        (Variant::S2,&[true;8],&[1],&[],2),
        (Variant::S2,&[true;8],&[],&[1],2),
        (Variant::S1,&[true],&[],&[],0),
    ];
    for (index,(variant,verdicts,poles,exhaust,entered)) in cases.into_iter().enumerate() {
        let new=retry_shape(&fixture,false,variant,verdicts,poles,exhaust);
        let old=retry_shape(&fixture,true,variant,verdicts,poles,exhaust);
        assert_eq!(new,old,"case {index}");
        // One reservation and one fresh nonce per entered attempt, in both.
        assert_eq!((new.1.len(),new.2,new.3),(entered,entered,entered),"case {index}");
    }
    // The provider has no state and ignores the attempt number: two calls give different nonces.
    let mut provider=OsAttemptSecrets { entropy: aspis_prover::state_only_entropy::OsEntropy {} };
    let a=provider.attempt_secrets(0).unwrap();
    let b=provider.attempt_secrets(0).unwrap();
    assert!(a.mask_nonce()!=b.mask_nonce());
}

// ---------------------------------------------------------------------------
// pv-r3a (review item 3): each pointer shell of this file against its generic twin, called with the same
// inputs; the twin is given a second `Digest32` implementation that is not `LegacyHashFn` (a struct
// computing the same SHA-256). The attempt secrets are fixed fixture values, so the proof bytes are compared.

#[derive(Clone,Copy)]
pub(crate) struct Sha256Twin;
impl aspis_core::Digest32 for Sha256Twin {
    fn digest(&self,parts:&[&[u8]])->[u8;32] {
        use sha2::{Digest,Sha256};
        let mut state=Sha256::new();
        for part in parts { state.update(part); }
        state.finalize().into()
    }
}

fn ledger_nonces(dir:&std::path::Path)->Vec<[u8;32]> {
    let mut out:Vec<[u8;32]>=std::fs::read_dir(dir).unwrap().map(|entry|{
        let record=std::fs::read(entry.unwrap().path()).unwrap();
        <[u8;32]>::try_from(&record[48..80]).unwrap()
    }).collect();
    out.sort();
    out
}

fn fixture_attempt(tag:u8)->StateOnlyAttemptSecrets {
    StateOnlyAttemptSecrets::deterministic_spend_fixture([tag;32],[tag.wrapping_add(1);32],[tag.wrapping_add(2);32])
}

#[test]
fn pv_r3a_attempt_shell_matches_generic_twin() {
    let mut accepted=0;
    for withdrawal in [false,true] {
        let fixture=r0_fixture::prepare(withdrawal);
        for (tag,variant) in [(0x11u8,Variant::S2),(0x35,Variant::S2),(0x77,Variant::S2),(0x51,Variant::S1)] {
            let run=|pointer:bool| {
                let dir=fresh_ledger(if pointer {"r3a-shell"} else {"r3a-twin"});
                let mut ledger=DurableStateOnlyMaskNonceStore::open(&dir).unwrap();
                test_hooks::clear();
                let mut times=CheckTimesLog::default();
                let call=|ledger:&mut DurableStateOnlyMaskNonceStore,times:&mut CheckTimesLog| if pointer {
                    prove_masked_attempt_timed(fixture.public(),&fixture.compiled,variant,HOST_HASH,fixture_attempt(tag),ledger,times)
                } else {
                    prove_masked_attempt_timed_with_digest(fixture.public(),&fixture.compiled,variant,Sha256Twin,fixture_attempt(tag),ledger,times)
                };
                let first=call(&mut ledger,&mut times);
                // The same nonce again on the same ledger: refused before anything is derived.
                let second=call(&mut ledger,&mut times);
                drop(ledger);
                let nonces=ledger_nonces(&dir);
                let _=std::fs::remove_dir_all(&dir);
                (first,second,times.len(),nonces)
            };
            let shell=run(true);
            let twin=run(false);
            assert_eq!(shell,twin,"withdrawal {withdrawal} tag {tag}");
            assert_eq!(shell.3,[[tag;32]].to_vec());
            assert_eq!(shell.1,Err(Error::Semantic));
            if let Ok((proof,_))=&shell.0 { accepted+=1; verify_all(&fixture,proof); }
        }
    }
    std::println!("PV_R3A attempt twin: accepted {accepted} of 8 inputs");
}

/// A provider with fixed fixture secrets per attempt number; records the attempt numbers it is asked for.
struct FixtureSecrets { base:u8, asked:Vec<usize> }
impl AttemptSecretsProvider for FixtureSecrets {
    fn attempt_secrets(&mut self,k:usize)->Result<StateOnlyAttemptSecrets,Error> {
        self.asked.push(k);
        Ok(fixture_attempt(self.base.wrapping_add(4*k as u8)))
    }
}

#[test]
fn pv_r3a_retry_shell_matches_generic_twin() {
    let fixture=r0_fixture::prepare(false);
    let cases:[(Variant,Option<&[bool]>,u8);5]=[
        (Variant::S2,Some(&[true]),0x21),
        (Variant::S2,Some(&[false,false,true]),0x41),
        (Variant::S2,Some(&[false;9]),0x61),
        (Variant::S2,None,0x81),
        (Variant::S1,Some(&[true]),0xa1),
    ];
    for (index,(variant,verdicts,base)) in cases.into_iter().enumerate() {
        let run=|pointer:bool| {
            let dir=fresh_ledger(if pointer {"r3a-rshell"} else {"r3a-rtwin"});
            let mut ledger=DurableStateOnlyMaskNonceStore::open(&dir).unwrap();
            test_hooks::clear();
            if let Some(verdicts)=verdicts { test_hooks::force(verdicts); }
            let mut provider=FixtureSecrets{base,asked:Vec::new()};
            let mut times=CheckTimesLog::default();
            let out=if pointer {
                prove_masked_retrying_from_timed(fixture.public(),&fixture.compiled,variant,HOST_HASH,&mut ledger,&mut provider,&mut times)
            } else {
                prove_masked_retrying_from_timed_with_digest(fixture.public(),&fixture.compiled,variant,Sha256Twin,&mut ledger,&mut provider,&mut times)
            };
            let attempts:Vec<_>=test_hooks::attempts().into_iter().map(|a|(a.mask_nonce,a.g_digest,a.salt_digest,a.c1_root,a.forced_verdict,a.pole,a.exhausted)).collect();
            test_hooks::clear();
            drop(ledger);
            let nonces=ledger_nonces(&dir);
            let _=std::fs::remove_dir_all(&dir);
            (out.map(|found|(found.proof,found.audit,found.attempts)),provider.asked,attempts,times.len(),nonces)
        };
        let shell=run(true);
        let twin=run(false);
        assert_eq!(shell,twin,"case {index}");
        assert_eq!(shell.1,(0..shell.4.len()).collect::<Vec<_>>(),"one request per entered attempt, in order");
        if let Ok((proof,_,_))=&shell.0 { verify_all(&fixture,proof); }
    }
}

// ---------------------------------------------------------------------------
// pv-r3a: the hasher type `HostSha256` and the pointer-free entries.

/// `HostSha256` gives the digests of the client's hash pointer `HOST_HASH`, and of SHA-256 computed here,
/// on no part, empty parts, one part, many parts and long inputs.
#[test]
fn pv_r3a_host_sha256_is_the_host_hash() {
    let long:Vec<u8>=(0..(1usize<<20)+17).map(|i|(i*131+i/7) as u8).collect();
    let many:Vec<Vec<u8>>=(0..97usize).map(|i|(0..i*3%41).map(|j|(i+j) as u8).collect()).collect();
    let many_refs:Vec<&[u8]>=many.iter().map(|v|v.as_slice()).collect();
    let inputs:Vec<Vec<&[u8]>>=alloc::vec![
        alloc::vec![], alloc::vec![&[][..]], alloc::vec![&[][..],&[][..],&[][..]], alloc::vec![&b"a"[..]], alloc::vec![&[0u8;64][..]],
        alloc::vec![&[0u8;55][..]], alloc::vec![&[0u8;56][..]], alloc::vec![&b"ab"[..],&b"c"[..]], alloc::vec![&b"a"[..],&b"bc"[..]],
        alloc::vec![&long[..]], alloc::vec![&long[..1<<19],&long[1<<19..]], alloc::vec![&long[..],&[][..],&long[..77]], many_refs,
    ];
    for (index,parts) in inputs.iter().enumerate() {
        let got=aspis_core::Digest32::digest(&HostSha256,parts);
        assert_eq!(got,HOST_HASH(parts),"input {index}");
        assert_eq!(got,aspis_core::Digest32::digest(&LegacyHashFn(HOST_HASH),parts),"input {index}");
        assert_eq!(got,aspis_core::Digest32::digest(&Sha256Twin,parts),"input {index}");
        let mut into=[0u8;32];
        aspis_core::Digest32::digest_into(&HostSha256,parts,&mut into);
        assert_eq!(got,into,"input {index}");
    }
    // The split of the bytes into parts does not matter, the bytes do.
    assert_eq!(aspis_core::Digest32::digest(&HostSha256,&[b"ab",b"c"]),aspis_core::Digest32::digest(&HostSha256,&[b"a",b"bc"]));
    assert!(aspis_core::Digest32::digest(&HostSha256,&[b"abc"])!=aspis_core::Digest32::digest(&HostSha256,&[b"abd"]));
    assert_eq!(core::mem::size_of::<HostSha256>(),0);
}

/// The pointer entry with the SHA-256 pointer and a file-backed ledger against the pointer-free generic form
/// (`HostSha256`, and an in-memory nonce store as the generic store), on the same fixed attempt secrets:
/// proof bytes, audit, attempt count, provider calls, per-attempt records and number of check times are equal.
#[test]
fn pv_r3a_pointer_entry_matches_pointer_free_form() {
    let fixture=r0_fixture::prepare(true);
    let cases:[(Option<&[bool]>,u8);4]=[(Some(&[true]),0x19),(Some(&[false,true]),0x39),(Some(&[false;9]),0x59),(None,0x79)];
    for (index,(verdicts,base)) in cases.into_iter().enumerate() {
        let run=|pointer:bool| {
            test_hooks::clear();
            if let Some(verdicts)=verdicts { test_hooks::force(verdicts); }
            let mut provider=FixtureSecrets{base,asked:Vec::new()};
            let mut times=CheckTimesLog::default();
            let (out,reserved)=if pointer {
                let dir=fresh_ledger("r3a-pointer");
                let mut ledger=DurableStateOnlyMaskNonceStore::open(&dir).unwrap();
                let out=prove_masked_retrying_from_timed(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger,&mut provider,&mut times);
                drop(ledger);
                let reserved=ledger_nonces(&dir).len();
                let _=std::fs::remove_dir_all(&dir);
                (out,reserved)
            } else {
                let mut ledger=InMemoryStateOnlyMaskNonceStore::default();
                let out=prove_masked_retrying_from_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,&mut ledger,&mut provider,&mut times);
                // Every nonce the provider handed out is reserved in the store: a second reservation is refused.
                let context=|k:usize|[base.wrapping_add(4*k as u8);32];
                let reserved=provider.asked.iter().filter(|&&k|{
                    let public_bytes=fixture.public().public_bytes().unwrap();
                    !ledger.reserve(HOST_HASH(&[&public_bytes]),context(k))
                }).count();
                (out,reserved)
            };
            let attempts:Vec<_>=test_hooks::attempts().into_iter().map(|a|(a.mask_nonce,a.g_digest,a.salt_digest,a.c1_root,a.forced_verdict,a.pole,a.exhausted)).collect();
            test_hooks::clear();
            (out.map(|found|(found.proof,found.audit,found.attempts)),provider.asked,attempts,times.len(),reserved)
        };
        let pointer=run(true);
        let free=run(false);
        assert_eq!(pointer,free,"case {index}");
        assert_eq!(pointer.4,pointer.1.len(),"one reservation per entered attempt");
        if let Ok((proof,_,_))=&pointer.0 { verify_all(&fixture,proof); }
    }
}

/// Independent OS entropy can cause different public guard4 refusals in the two
/// shells. Require exact shapes when neither run has one; otherwise require the
/// same forced-verdict prefix, cap, fresh reservations and publication behavior,
/// allowing ONLY explicitly recorded guard4 refusals before the forced verdict.
#[test]
fn pv_r3a_os_entry_matches_pointer_free_entry() {
    let fixture=r0_fixture::prepare(false);
    for (index,verdicts) in [&[true][..],&[false,false,true][..],&[false;9][..]].into_iter().enumerate() {
        let run=|old:bool| {
            let dir=fresh_ledger(if old {"r3a-os-pin"}else{"r3a-os-free"});
            let mut ledger=DurableStateOnlyMaskNonceStore::open(&dir).unwrap();
            test_hooks::clear();test_hooks::force(verdicts);
            let mut times=CheckTimesLog::default();
            let out=if old {prove_masked_retrying_pinned(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger)}
                else {prove_masked_retrying_sha256_timed(fixture.public(),&fixture.compiled,Variant::S2,&mut ledger,&mut times)};
            let attempts=test_hooks::attempts();test_hooks::clear();drop(ledger);
            let reserved=ledger_nonces(&dir).len(); // Retain the host fixture ledger.
            assert_eq!(reserved,attempts.len());assert_eq!(distinct(attempts.iter().map(|a|a.mask_nonce)),attempts.len());
            assert!(!attempts.is_empty() && attempts.len()<=ATTEMPT_CAP);
            let mut reached=0;let mut public_refusals=0;let mut accepted=false;
            for (i,a) in attempts.iter().enumerate(){
                assert!(!a.pole && !a.exhausted);
                if a.guard4==Some(false){public_refusals+=1;assert_eq!(a.forced_verdict,None);assert_eq!(a.c1_root,None);}
                else {assert_eq!(a.guard4,Some(true));let expected=*verdicts.get(reached).unwrap_or(&true);reached+=1;
                    assert_eq!(a.forced_verdict,Some(expected));assert!(a.c1_root.is_some());
                    if expected {assert_eq!(i+1,attempts.len());accepted=true;}
                }
            }
            if accepted {let found=out.as_ref().expect("forced acceptance returns a proof");assert_eq!(found.attempts,attempts.len());assert_eq!(found.proof.len(),crate::verifier::PROOF_BYTES);}
            else {assert!(matches!(out,Err(Error::AttemptsExhausted)));assert_eq!(attempts.len(),ATTEMPT_CAP);}
            if old {if let Ok(found)=&out {verify_all(&fixture,&found.proof);}}
            let shape:RetryShape=(out.map(|found|(found.attempts,found.audit,found.proof.len())),attempts.iter().map(|a|(a.pole,a.exhausted,a.forced_verdict,a.c1_root.is_some())).collect(),reserved,distinct(attempts.iter().map(|a|a.mask_nonce)));
            std::println!("G4_OS_RETRY case={index} old={old} public_refusals={public_refusals} reached={reached} attempts={}",attempts.len());
            (shape,public_refusals)
        };
        let (old,old_refusals)=run(true);let (new,new_refusals)=run(false);
        if old_refusals==0 && new_refusals==0 {assert_eq!(new,old,"case {index}");}
        else if let (Ok((_,a,_)),Ok((_,b,_)))=(&old.0,&new.0) {assert_eq!(a,b,"case {index} audit");}
    }
}

// ---------------------------------------------------------------------------
// pv-r3a: the anchor `r1p_verdict_core` (the pure core `p_r1_core`) against the verdict of the timed wrapper
// `p_r1_check` that the prover calls. A panic of the core is read as `false`, as the wrapper does.

fn core_verdict(challenges:&R1PublicChallenges)->bool {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(||r1p_verdict_core(challenges))).unwrap_or(false)
}

#[test]
fn pv_r3a_verdict_core_matches_the_check() {
    let mut seen=[0usize;2];
    let mut compare=|challenges:&R1PublicChallenges,label:&str| {
        let (accepted,_)=aspis_z4b_probe::p_r1_check(challenges);
        seen[accepted as usize]+=1;
        assert_eq!(core_verdict(challenges),accepted,"{label}");
    };
    for withdrawal in [false,true] {
        let fixture=r0_fixture::prepare(withdrawal);
        // The challenges of real attempts with fixed secrets: recorded by the test hook of `public_check`.
        test_hooks::clear();
        let _=test_hooks::take_challenges();
        for tag in [0x13u8,0x2b,0x47,0x5d,0x71,0x8f] {
            let dir=fresh_ledger("r3a-core");
            let mut ledger=DurableStateOnlyMaskNonceStore::open(&dir).unwrap();
            let mut times=CheckTimesLog::default();
            let _=prove_masked_attempt_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,fixture_attempt(tag),&mut ledger,&mut times);
            drop(ledger);
            let _=std::fs::remove_dir_all(&dir);
        }
        let recorded=test_hooks::take_challenges();
        assert_eq!(recorded.len(),6);
        for (index,challenges) in recorded.iter().enumerate() {
            compare(challenges,"recorded");
            // Failing-path inputs: one field of the recorded challenges changed at a time.
            let mut changed=challenges.clone(); changed.gamma=changed.kappa; compare(&changed,"gamma");
            let mut changed=challenges.clone(); changed.alpha0=changed.alpha1; compare(&changed,"alpha0");
            let mut changed=challenges.clone(); changed.alpha[index%10]=changed.alpha[(index+1)%10]; compare(&changed,"alpha");
            let mut changed=challenges.clone(); changed.z.swap(0,1); compare(&changed,"z");
            let mut changed=challenges.clone(); changed.queries.reverse(); compare(&changed,"queries reversed");
            let mut changed=challenges.clone(); changed.queries[index%22]=changed.queries[(index+5)%22]; compare(&changed,"query repeated");
            let mut changed=challenges.clone(); changed.queries.pop(); compare(&changed,"query missing");
            let mut changed=challenges.clone(); changed.queries[0]=u32::MAX; compare(&changed,"query out of range");
        }
    }
    std::println!("PV_R3A verdict core: rejected {} accepted {}",seen[0],seen[1]);
    assert!(seen[0]>0 && seen[1]>0);
}

// ---------------------------------------------------------------------------
// pv-r4c: the boundary `r1p_verdict_or_reject` (the panic catch around the pure core, the verdict of the client
// of record) against the verdict of the timed wrapper `p_r1_check`, and the proving path with the check
// `CoreCheck` against the same path with a `CheckTimesLog`. Tests on the listed inputs.

/// How the pure core ends on one input: `Ok(true)` accepted, `Ok(false)` rejected by a returned `false`,
/// `Err(())` rejected by a panic.
fn core_outcome(challenges:&R1PublicChallenges)->Result<bool,()> {
    std::panic::catch_unwind(||r1p_verdict_core(challenges)).map_err(|_|())
}

/// Challenges that are not those of an attempt: generated field elements, two points on the circle, 22
/// distinct queries (the generator of the checker crate's own differential tests).
fn generated_challenges(seed:u64)->R1PublicChallenges {
    let mut state=seed.wrapping_mul(0x9e3779b97f4a7c15)|1;
    let mut next=move||{ state^=state>>12; state^=state<<25; state^=state>>27; state=state.wrapping_mul(0x2545f4914f6cdd1d); state };
    let mut m=||M31((next()%u64::from(aspis_core::field::P)) as u32);
    let mut q=||K{c0:CM31::new(m(),m()),c1:CM31::new(m(),m())};
    let alpha:[K;10]=core::array::from_fn(|_|q());
    let mut point=||loop {
        let t=q();
        if let Some(den)=K::ONE.add(t.mul(t)).try_inv() { break [K::ONE.sub(t.mul(t)).mul(den),t.add(t).mul(den)]; }
    };
    let z=[point(),point()];
    let mut w=||E::new(q(),q());
    let (gamma,kappa,alpha0,alpha1)=(w(),w(),w(),w());
    let queries:Vec<u32>=(0..22u32).map(|i|(seed as u32).wrapping_mul(977).wrapping_add(i*11_939)%(1<<18)).collect();
    assert_eq!(distinct(queries.iter().copied()),22);
    R1PublicChallenges{alpha,z,gamma,kappa,alpha0,alpha1,queries}
}

/// Fast (no whole check runs): inputs the check refuses at its first stage, two by a returned `false` and
/// two by a panic. The boundary gives the wrapper's verdict on each; `CoreCheck` is the boundary; nothing
/// reaches this thread's check-time store through the boundary; and a panic caught by the boundary has run
/// the process panic hook once (the boundary does not replace or silence the hook), a returned `false` not
/// at all.
#[test]
fn pv_r4c_boundary_on_first_stage_rejections() {
    let base=generated_challenges(1);
    let mut repeated=base.clone(); repeated.queries[5]=repeated.queries[3];
    let mut outside=base.clone(); outside.queries[0]=1<<18;
    let mut short=base.clone(); short.queries.pop();
    let mut none=base.clone(); none.queries.clear();
    let cases:[(&str,&R1PublicChallenges,Result<bool,()>);4]=[("query repeated",&repeated,Ok(false)),("query outside the domain",&outside,Ok(false)),("21 queries",&short,Err(())),("no query",&none,Err(()))];
    let _=take_check_times();
    for (label,challenges,want) in cases {
        assert_eq!(core_outcome(challenges),want,"{label}");
        assert!(!r1p_verdict_or_reject(challenges),"{label}");
        assert!(!CoreCheck.accepted(challenges),"{label}");
        assert_eq!(take_check_times().len(),0,"{label}: the boundary leaves no check time");
        let (accepted,_)=aspis_z4b_probe::p_r1_check(challenges);
        assert!(!accepted,"{label}");
        // The timed form of the same trait: the wrapper's verdict, and one duration record per call.
        let mut log=CheckTimesLog::default();
        assert!(!log.accepted(challenges),"{label}");
        assert_eq!(log.len(),1,"{label}");
    }
    // The panic hook: counted under the lock the other hook-swapping tests of this crate use.
    let guard=crate::differential_hook::LOCK.lock().unwrap_or_else(|poisoned|poisoned.into_inner());
    static HOOK_CALLS:core::sync::atomic::AtomicUsize=core::sync::atomic::AtomicUsize::new(0);
    let previous=std::panic::take_hook();
    std::panic::set_hook(alloc::boxed::Box::new(|_|{ HOOK_CALLS.fetch_add(1,core::sync::atomic::Ordering::SeqCst); }));
    let before=HOOK_CALLS.load(core::sync::atomic::Ordering::SeqCst);
    let on_false=r1p_verdict_or_reject(&repeated);
    let after_false=HOOK_CALLS.load(core::sync::atomic::Ordering::SeqCst);
    let on_panic=r1p_verdict_or_reject(&short);
    let after_panic=HOOK_CALLS.load(core::sync::atomic::Ordering::SeqCst);
    std::panic::set_hook(previous);
    drop(guard);
    assert!(!on_false && !on_panic);
    // Other tests of this binary may panic on other threads while the counting hook is installed, so the
    // counts are lower bounds on the panic branch and exact only when this test runs alone.
    assert!(after_panic>after_false,"a panic caught by the boundary has run the process hook");
    std::println!("PV_R4C hook calls: returned false {} panic {}",after_false-before,after_panic-after_false);
}

/// The challenges of real attempts with fixed secrets (recorded by the test hook of `public_check`), and for
/// each the changed copies: the boundary against the wrapper, and how the core ends on each.
#[test]
fn pv_r4c_boundary_matches_the_check_on_real_attempts() {
    // [accepted, returned false, panic] by label
    let mut classes:alloc::collections::BTreeMap<&str,[usize;3]>=alloc::collections::BTreeMap::new();
    let mut compare=|challenges:&R1PublicChallenges,label:&'static str| {
        let (accepted,_)=aspis_z4b_probe::p_r1_check(challenges);
        assert_eq!(r1p_verdict_or_reject(challenges),accepted,"{label}");
        // An accepted input ended with `true`; for a rejected one the core is run once more to see how.
        let class=if accepted {0} else { match core_outcome(challenges) { Ok(false)=>1, Err(())=>2, Ok(true)=>panic!("{label}: core accepts") } };
        classes.entry(label).or_insert([0;3])[class]+=1;
    };
    for withdrawal in [false,true] {
        let fixture=r0_fixture::prepare(withdrawal);
        test_hooks::clear();
        let _=test_hooks::take_challenges();
        for tag in [0x17u8,0x33,0x4f] {
            let mut ledger=InMemoryStateOnlyMaskNonceStore::default();
            let mut times=CheckTimesLog::default();
            let _=prove_masked_attempt_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,fixture_attempt(tag),&mut ledger,&mut times);
        }
        let recorded=test_hooks::take_challenges();
        assert_eq!(recorded.len(),3);
        for (index,challenges) in recorded.iter().enumerate() {
            assert_eq!(challenges.queries.len(),22);
            compare(challenges,"recorded");
            let mut changed=challenges.clone(); changed.gamma=changed.kappa; compare(&changed,"gamma");
            let mut changed=challenges.clone(); changed.alpha0=changed.alpha1; compare(&changed,"alpha0");
            let mut changed=challenges.clone(); changed.alpha[index%10]=changed.alpha[(index+1)%10]; compare(&changed,"alpha");
            let mut changed=challenges.clone(); changed.z.swap(0,1); compare(&changed,"z");
            let mut changed=challenges.clone(); changed.z[1]=changed.z[0]; compare(&changed,"z equal");
            let mut changed=challenges.clone(); changed.queries.reverse(); compare(&changed,"queries reversed");
            let mut changed=challenges.clone(); changed.queries[index%22]=changed.queries[(index+5)%22]; compare(&changed,"query repeated");
            let mut changed=challenges.clone(); changed.queries[0]=u32::MAX; compare(&changed,"query out of range");
            let mut changed=challenges.clone(); changed.queries.pop(); compare(&changed,"21 queries");
            let mut changed=challenges.clone(); let extra=(0..1u32<<18).find(|u|!changed.queries.contains(u)).unwrap(); changed.queries.push(extra); compare(&changed,"23 queries");
            let mut changed=challenges.clone(); changed.queries.clear(); compare(&changed,"no query");
        }
    }
    let mut total=[0usize;3];
    for (label,class) in &classes {
        std::println!("PV_R4C_BOUNDARY {label}: accepted {} returned-false {} panic {}",class[0],class[1],class[2]);
        for i in 0..3 { total[i]+=class[i]; }
    }
    std::println!("PV_R4C_BOUNDARY total: accepted {} returned-false {} panic {}",total[0],total[1],total[2]);
    // The challenges of a real attempt carry 22 queries; on these the core did not panic.
    assert_eq!(classes["recorded"][2],0);
    assert!(total[0]>0 && total[1]>0 && total[2]>0);
}

/// The retry loop with the check of the client of record (`CoreCheck`) against the same loop with a
/// `CheckTimesLog` (the timed wrapper), `HostSha256`, the same fixed attempt secrets: proof bytes, audit,
/// attempt count, provider calls, per-attempt records and reserved nonces are equal. The timed form leaves one
/// duration record per check in its log; neither form writes to this thread's check-time store.
#[test]
fn pv_r4c_core_check_path_matches_timed_path() {
    let cases:[(bool,Option<&[bool]>,u8);4]=[(false,None,0x23),(true,None,0x43),(false,Some(&[false,true]),0x63),(true,Some(&[false;9]),0x83)];
    for (index,(withdrawal,verdicts,base)) in cases.into_iter().enumerate() {
        let fixture=r0_fixture::prepare(withdrawal);
        let run=|core:bool| {
            test_hooks::clear();
            if let Some(verdicts)=verdicts { test_hooks::force(verdicts); }
            let _=take_check_times();
            let mut provider=FixtureSecrets{base,asked:Vec::new()};
            let mut ledger=InMemoryStateOnlyMaskNonceStore::default();
            let mut times=CheckTimesLog::default();
            let out=if core {
                prove_masked_retrying_from_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,&mut ledger,&mut provider,&mut CoreCheck)
            } else {
                prove_masked_retrying_from_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,&mut ledger,&mut provider,&mut times)
            };
            let public_bytes=fixture.public().public_bytes().unwrap();
            let reserved=provider.asked.iter().filter(|&&k|!ledger.reserve(HOST_HASH(&[&public_bytes]),[base.wrapping_add(4*k as u8);32])).count();
            let attempts:Vec<_>=test_hooks::attempts().into_iter().map(|a|(a.mask_nonce,a.g_digest,a.salt_digest,a.c1_root,a.forced_verdict,a.pole,a.exhausted)).collect();
            test_hooks::clear();
            assert_eq!(take_check_times().len(),0,"case {index}: nothing reaches the thread's store");
            ((out.map(|found|(found.proof,found.audit,found.attempts)),provider.asked,attempts,reserved),times.len())
        };
        let (core,core_times)=run(true);
        let (timed,timed_times)=run(false);
        assert_eq!(core,timed,"case {index}");
        assert_eq!(core_times,0,"case {index}");
        // One duration record per check that ran: every entered attempt without forced verdicts, none with.
        assert_eq!(timed_times,if verdicts.is_some() {0} else {timed.1.len()},"case {index}");
        assert_eq!(core.3,core.1.len(),"case {index}: one reservation per entered attempt");
        match &core.0 {
            Ok((proof,_,attempts))=>{ verify_all(&fixture,proof); std::println!("PV_R4C_PATH case {index} ok attempts {attempts}"); }
            Err(error)=>std::println!("PV_R4C_PATH case {index} error {error:?}"),
        }
    }
}

// Force only the first attempt's public wide challenge into K. The final coverage
// predicate must refuse through the ordinary retry boundary, without reaching the
// forced P_R1 verdict or returning a proof for that attempt.
std::thread_local! {static GUARD4_SQUEEZES:core::cell::Cell<usize>=const{core::cell::Cell::new(0)};}
#[derive(Clone,Copy)]
struct Guard4GammaInK;
impl Digest32 for Guard4GammaInK {
    fn digest(&self,parts:&[&[u8]])->[u8;32]{
        let mut out=HOST_HASH(parts);
        if parts.len()==2 && parts[0].len()==32 && parts[1]==[1]{
            let i=GUARD4_SQUEEZES.with(|v|{let i=v.get();v.set(i+1);i});
            if i==27{out=[0;32];out[0]=7;}
        }
        out
    }
}
#[test]
fn guard4_refusal_uses_existing_retry_boundary(){
    let fixture=r0_fixture::prepare(false);
    let mut store=InMemoryStateOnlyMaskNonceStore::default();
    let mut provider=FixtureSecrets{base:0x13,asked:Vec::new()};
    let mut times=CheckTimesLog::default();
    test_hooks::clear();test_hooks::force(&[true]);GUARD4_SQUEEZES.with(|v|v.set(0));
    let first=prove_masked_attempt_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,Guard4GammaInK,provider.attempt_secrets(0).unwrap(),&mut store,&mut times);
    assert_eq!(first,Err(Error::Rejected));assert!(times.is_empty());
    let attempts=test_hooks::attempts();assert_eq!(attempts.len(),1);
    assert_eq!(attempts[0].guard4,Some(false));assert_eq!(attempts[0].forced_verdict,None);
    assert_eq!(attempts[0].c1_root,None);
    let mut store=InMemoryStateOnlyMaskNonceStore::default();
    let mut provider=FixtureSecrets{base:0x13,asked:Vec::new()};
    test_hooks::clear();test_hooks::force(&[true]);GUARD4_SQUEEZES.with(|v|v.set(0));
    let out=retry_attempt(fixture.public(),&fixture.compiled,Variant::S2,Guard4GammaInK,&mut store,&mut provider,0,&mut times).unwrap();
    let attempts=test_hooks::attempts();test_hooks::clear();
    assert_eq!(out.attempts,2);assert_eq!(provider.asked,[0,1]);assert_eq!(attempts.len(),2);
    assert_eq!(attempts[0].guard4,Some(false));assert_eq!(attempts[0].forced_verdict,None);
    assert_eq!(attempts[1].guard4,Some(true));assert_eq!(attempts[1].forced_verdict,Some(true));
    assert_ne!(attempts[0].mask_nonce,attempts[1].mask_nonce);
    assert_eq!(out.proof.len(),crate::verifier::PROOF_BYTES);
}

#[test]
fn pin3_equal_circle_points_retries() {
    assert_eq!(semantic_error(SError::EqualCirclePoints), Error::Rejected);
    assert_eq!(semantic_error(SError::ActivePole), Error::Rejected);
}

#[test]
fn pin3_query_exhaustion_retries() {
    assert_eq!(query_error(Error::Transcript), Error::Rejected);
    assert_eq!(query_error(Error::Allocation), Error::Allocation);
}

/// One deterministic fixture measurement per process; output files stay in the lane.
#[cfg(feature="quick-check")]
#[test]
#[ignore]
fn quick_prover_fixture_measurement() {
    use alloc::format;
    use std::time::Instant;
    let seed: u8 = std::env::var("QUICK_SEED").unwrap().parse().unwrap();
    let mode = std::env::var("QUICK_MODE").unwrap();
    let dir = std::env::var("QUICK_OUTPUT").unwrap();
    let fixture = r0_fixture::prepare(false);
    let public = fixture.public().public_bytes().unwrap();
    let mut provider = |attempt: usize| {
        let seed = HOST_HASH(&[b"quick-prover-fixture-seed", &[seed], &(attempt as u64).to_le_bytes()]);
        let secret = |domain: &[u8]| fixture_secret(HOST_HASH,domain,&seed,&public,Variant::S2).unwrap();
        Ok(StateOnlyAttemptSecrets::deterministic_spend_fixture(
            secret(b"UNPROVED:R1:fixture-mask-nonce"),
            secret(b"UNPROVED:R1:fixture-field-entropy"),
            secret(b"UNPROVED:R1:fixture-leaf-seed")))
    };
    let mut store = InMemoryStateOnlyMaskNonceStore::default();
    test_hooks::clear();
    let now = Instant::now();
    let out = if mode == "standard" {
        prove_masked_retrying_from_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,&mut store,&mut provider,&mut CoreCheck)
    } else {
        assert_eq!(mode,"quick");
        prove_masked_retrying_from_timed_with_digest(fixture.public(),&fixture.compiled,Variant::S2,HostSha256,&mut store,&mut provider,&mut NonDegenerateCheck)
    }.expect("proof attempt");
    let proving = now.elapsed().as_secs_f64();
    let path = std::path::Path::new(&dir).join(format!("standard-{seed}.proof"));
    if mode == "standard" { std::fs::write(path, &out.proof).unwrap(); }
    else {
        if seed <= 5 { assert_eq!(out.proof, std::fs::read(path).unwrap(), "proof bytes differ for seed {seed}"); }
        let now = Instant::now();
        crate::dense::verify(fixture.public(), &out.proof, HOST_HASH).expect("dense verifier");
        std::println!("QUICK_VERIFY seed={seed} accepted=true seconds={:.6}", now.elapsed().as_secs_f64());
    }
    std::println!("QUICK_PROOF mode={mode} seed={seed} attempts={} seconds={proving:.6} bytes={}", out.attempts, out.proof.len());
}

/// Privacy requirement: the ciphertext digest is part of the statement, so it cannot vary with the
/// internal attempt index. Eight forced attempts of one call absorb byte-identical public bytes, and
/// the statement's delivery digest is the final 32 of them; a published proof verifies against that
/// statement and no other digest.
#[test]
fn delivery_digest_is_identical_across_internal_attempts_of_one_call() {
    for withdrawal in [false,true] {
        let digest=[0xd7u8;32];
        let fixture=r0_fixture::prepare_with_delivery(withdrawal,37,digest);
        let ledger_dir=fresh_ledger("delivery");
        let mut ledger=DurableStateOnlyMaskNonceStore::open(&ledger_dir).unwrap();
        test_hooks::force(&[false,false,false,false,false,false,false,true]);
        let out=prove_masked_retrying(fixture.public(),&fixture.compiled,Variant::S2,HOST_HASH,&mut ledger).expect("eighth attempt accepted");
        let publics=test_hooks::publics();
        test_hooks::clear();
        assert_eq!(out.attempts,8);
        assert_eq!(publics.len(),8,"one public serialization per attempt");
        assert!(publics.iter().all(|p|p==&publics[0]),"public bytes differ between attempts");
        let n=publics[0].len();
        assert_eq!(&publics[0][n-40..n-8],&digest,"the delivery digest precedes the final anchor_sequence field");
        assert_eq!(&publics[0][n-76..n-72],&37u32.to_le_bytes());
        let anchor=match &fixture.statement {
            aspis_statement::pool_v1::PoolV1PairForestTerminalStatementV1::PrivateTransfer{public,..}=>public.anchor_sequence,
            aspis_statement::pool_v1::PoolV1PairForestTerminalStatementV1::Withdrawal{public,..}=>public.anchor_sequence,
        };
        assert_eq!(&publics[0][n-8..],&anchor.to_le_bytes(),"anchor_sequence is the last public field");
        drop(ledger);
        verify_all(&fixture,&out.proof);
        // The same proof does not verify under any other delivery digest.
        let other=r0_fixture::prepare_with_delivery(withdrawal,37,[0xd8u8;32]);
        let other_public=statement_bytes(&other);
        assert!(crate::verifier::tx1(other.public(),&other_public,&out.proof,crate::verifier::SPLIT,LegacyHashFn(HOST_HASH),None).and_then(|c|crate::verifier::tx2(&other_public,&out.proof,&c,LegacyHashFn(HOST_HASH),None)).is_err(),"proof accepted under a different digest");
        let _=std::fs::remove_dir_all(&ledger_dir);
    }
}
