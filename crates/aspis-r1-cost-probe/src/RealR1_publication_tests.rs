use super::*;
use alloc::{vec, format};
use crate::{prover::AttemptSecretsProvider, RealR1_client::ProofAccountAttemptSecrets};
use aspis_prover::r0_fixture;

#[derive(Clone, Default, Debug, PartialEq)]
struct Tape { calls: Vec<Vec<u8>>, zero: usize, fail: Option<usize> }
impl EntropySource for Tape {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), getrandom::Error> {
        let k = self.calls.len();
        for (i, b) in bytes.iter_mut().enumerate() { *b = (k * 31 + i * 17 + 7) as u8; }
        if k < self.zero { bytes[..32].fill(0); }
        self.calls.push(bytes.to_vec());
        if self.fail == Some(k) { Err(getrandom::Error::UNSUPPORTED) } else { Ok(()) }
    }
}
#[derive(Default, Debug, PartialEq)]
struct RecordingStore { held: Vec<([u8;32],[u8;32])>, events: Vec<([u8;32],[u8;32],bool)>, refuse: bool }
impl StateOnlyMaskNonceStore for RecordingStore {
    fn reserve(&mut self,digest:[u8;32],nonce:[u8;32])->bool {
        let accept = !self.refuse && !self.held.iter().any(|(_,n)| *n==nonce);
        self.events.push((digest,nonce,accept));
        if accept { self.held.push((digest,nonce)); }
        accept
    }
}
fn keys() -> [[u8;32];8] { core::array::from_fn(|k| [k as u8 + 1;32]) }

#[test]
fn publication_provider_matches_original_policy() {
    for zero in [0, 1, 15, 16] {
        for fail in [None, Some(0), Some(1), Some(15)] {
            let a = Tape { zero, fail, ..Tape::default() };
            let mut b = a.clone();
            let mut new = PublicationSecrets { keys: keys(), entered: 0, entropy: a };
            let mut entered = 0;
            let mut old = ProofAccountAttemptSecrets { entropy: &mut b, proof_account: |k| {
                assert_eq!(k, entered, "selected adapter callback order changed");
                let nonce = keys()[k]; entered += 1; nonce
            }};
            for k in 0..8 {
                let new_result = new.attempt_secrets(k).map(|s| s.mask_nonce());
                let old_result = old.attempt_secrets(k).map(|s| s.mask_nonce());
                assert_eq!(new_result, old_result);
                if new_result.is_err() { break; }
            }
            drop(old);
            let count = new.entered;
            let a = new.entropy;
            assert_eq!(count, entered);
            assert_eq!(a,b);
        }
    }
}

// The former planner's post-processing, with its original pack body retained
// separately by one_tx's test pin. No new retry algorithm is used here.
fn pinned(f: &r0_fixture::Fixture, store: &mut impl StateOnlyMaskNonceStore,
          entropy: &mut Tape, keys: [[u8;32];8]) -> Result<Publication, PublicationError> {
    let mut entered = 0;
    let mut provider = ProofAccountAttemptSecrets { entropy, proof_account: |k| {
        assert_eq!(k, entered, "selected adapter callback order changed");
        let nonce = keys[k]; entered += 1; nonce
    }};
    let result = prover::prove_masked_retrying_from_timed_with_digest(f.public(), &f.compiled,
        Variant::S2, prover::HostSha256, store, &mut provider, &mut prover::NonDegenerateCheck)
        .map_err(PublicationError::Prover)?;
    if !(1..=8).contains(&result.attempts) || result.attempts != entered {
        return Err(PublicationError::InvalidSuccessfulCount);
    }
    let body = one_tx::pack(f.public(), &result.proof, prover::HostSha256).map_err(PublicationError::Prover)?;
    one_tx::verify(f.public(), &body, prover::HostSha256, None).map_err(PublicationError::Prover)?;
    if body.len() != one_tx::format::PROOF_BYTES { return Err(PublicationError::PackedLength); }
    let mut proof = encode_pool_v1_pair_verified_afterstate_v1(&f.compiled.public_statement.candidate_afterstate)
        .map_err(PublicationError::Afterstate)?.to_vec();
    proof.extend_from_slice(&body);
    Ok(Publication { proof, selected_account_index: result.attempts-1, attempts: result.attempts, audit: result.audit })
}

#[test]
fn publication_bytes_attempts_errors_and_retained_events_match_planner() {
    for withdrawal in [false,true] {
        let f = r0_fixture::prepare(withdrawal);
        // Success at 1,2,8; exhaustion; partial entropy error; zero-block
        // retries; repeated public nonce; and a refused first reservation.
        for case in 0..8 {
            let mut verdicts = vec![false; match case { 0=>1,1=>2,2=>8,_=>8 }];
            if case < 3 { *verdicts.last_mut().unwrap() = true; }
            let mut account_keys = keys();
            if case == 6 { account_keys[1] = account_keys[0]; }
            let mut tape = Tape::default();
            if case == 4 { tape.fail = Some(1); }
            if case == 5 { tape.zero = 1; verdicts = vec![true]; }
            let run = |new:bool| {
                let mut tape = tape.clone();
                let mut store = RecordingStore { refuse: case == 7, ..RecordingStore::default() };
                prover::test_hooks::clear(); prover::test_hooks::force(&verdicts);
                let result = if new {
                    let (result, returned, entered) = prove_for_publication(f.public(), &f.compiled, &mut store, tape, account_keys);
                    tape = returned;
                    let expected_entered = match case { 0=>1, 1=>2, 2|3=>8, 4|6=>2, 5|7=>1, _=>unreachable!() };
                    assert_eq!(entered, expected_entered, "returned entered count, case {case}");
                    result
                }
                    else { pinned(&f, &mut store, &mut tape, account_keys) };
                let attempts:Vec<_> = prover::test_hooks::attempts().into_iter().map(|a|
                    (a.mask_nonce,a.g_digest,a.salt_digest,a.c1_root,a.forced_verdict,a.pole,a.exhausted)).collect();
                prover::test_hooks::clear();
                (result.map(|p| (p.proof,p.selected_account_index,p.attempts,p.audit))
                    .map_err(|e| format!("{e:?}")),tape,attempts,store)
            };
            let old=run(false); let new=run(true);
            assert_eq!(new,old,"operation {withdrawal} case {case}");
            if case < 3 {
                let p = new.0.as_ref().unwrap(); assert_eq!((p.1,p.2),(verdicts.len()-1,verdicts.len()));
                assert_eq!(new.3.held.len(),verdicts.len());
                assert!(new.3.events.iter().all(|e| e.2));
            }
            if case == 6 { assert_eq!(new.0.as_ref().unwrap_err(),"Prover(Semantic)"); assert_eq!(new.3.held.len(),1); }
            if case == 7 { assert_eq!(new.0.as_ref().unwrap_err(),"Prover(Semantic)"); assert!(new.3.held.is_empty()); }
        }
    }
}
impl EntropySource for &mut Tape {
    fn fill(&mut self, bytes: &mut [u8]) -> Result<(), getrandom::Error> { (**self).fill(bytes) }
}

#[test]
fn publication_frame_matches_unchanged_encoder() {
    use aspis_core::field::{M31,P};
    let f = r0_fixture::prepare(false);
    let original = f.compiled.public_statement.candidate_afterstate;
    let compare = |state:&PoolV1PairVerifiedAfterstateV1| {
        for body in [&[][..], &[7u8][..], &[0u8;32][..]] {
            let old = encode_pool_v1_pair_verified_afterstate_v1(state).map(|p| {let mut out=p.to_vec();out.extend_from_slice(body);out});
            assert_eq!(frame_for_publication(state,body),old);
        }
    };
    compare(&original);
    for index in [0,1,1<<20,(1<<20)+1] { let mut state=original;state.next_pair_index=index;compare(&state); }
    for limb in 0..8 {
        let mut state=original;state.next_root[limb]=M31(P);compare(&state);
        for level in 0..20 { let mut state=original;state.next_frontier[level][limb]=M31(P);compare(&state); }
    }
    for n in 0..128 {
        let mut state=original;
        state.next_pair_index=n+1;
        state.next_root=core::array::from_fn(|i|M31(((n as usize*37+i)%P as usize)as u32));
        state.next_frontier=core::array::from_fn(|j|core::array::from_fn(|i|M31(((j*129+i+n as usize)%P as usize)as u32)));
        compare(&state);
    }
}

#[cfg(feature = "trace")]
#[test]
fn publication_trace_matches_original_policy_and_keeps_semantic_tags() {
    let f = r0_fixture::prepare(false);
    let run = |new: bool| {
        let mut store = RecordingStore::default();
        let mut tape = Tape::default();
        prover::test_hooks::clear();
        prover::test_hooks::force(&[true]);
        crate::trace::take();
        let result = if new {
            let (result, returned, entered) = prove_for_publication(
                f.public(), &f.compiled, &mut store, tape, keys());
            tape = returned;
            assert_eq!(entered, 1);
            result
        } else { pinned(&f, &mut store, &mut tape, keys()) };
        assert!(result.is_ok());
        let trace = crate::trace::take();
        prover::test_hooks::clear();
        (trace, tape)
    };
    let old = run(false);
    let new = run(true);
    assert_eq!(new, old);
    for tag in [0, 1, 2, 3] {
        assert!(new.0.iter().any(|row| row.0 == tag), "missing semantic trace tag {tag}");
    }
}
