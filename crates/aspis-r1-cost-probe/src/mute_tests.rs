//! Tests of the muted copy constraint (the LogUp challenge chi may equal a slot value). Needs `--features "prover release-quick"`.
//! a. round trip through the two-transaction, packed one-transaction and dense verifiers, both fixtures, length pinned;
//! b. forced pole: chi forced onto a weighted producer value, a weighted consumer value, and zero, in the prover's
//!    transcript and the verifier's; c. tampered proofs rejected; d. a cheating helper row is caught by the muted terminal.
extern crate std;
use std::{boxed::Box, vec::Vec, println};
use aspis_core::{digest::LegacyHashFn, field::{M31, QM31, CM31}};
use aspis_prover::{state_only_entropy::StateOnlyAttemptSecrets, state_only_hiding::InMemoryStateOnlyMaskNonceStore, HOST_HASH};
use aspis_statement::pool_v1::pair_forest_trace::pool_v1_pair_forest_copy_rows_v1;
use crate::{prover, transport::Variant, verifier::{self, candidate::one_tx, Error}, r1_wire::chi_hook};

/// The prover keeps large arrays on the stack (guard check): run each test body on a 64 MiB thread.
fn big(f: impl FnOnce() + Send + 'static) { std::thread::Builder::new().stack_size(64 * 1024 * 1024).spawn(f).unwrap().join().unwrap(); }

fn lift(x: u32) -> QM31 { QM31::from_cm31(CM31::from_m31(M31(x))) }

struct Made { proof: Vec<u8>, public_bytes: Vec<u8> }
fn prove(fixture: &aspis_prover::r0_fixture::Fixture, run: u8) -> Result<Made, Error> {
    let public_bytes = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap();
    let mut n = [0u8; 32]; n[0] = run + 1;
    let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(n, [run + 7; 32], [run + 9; 32]);
    let mut store = InMemoryStateOnlyMaskNonceStore::default();
    let (proof, _) = prover::prove_masked_attempt_timed_with_digest(fixture.public(), &fixture.compiled, Variant::S2, LegacyHashFn(HOST_HASH), attempt, &mut store, &mut prover::NonDegenerateCheck)?;
    Ok(Made { proof, public_bytes: public_bytes.to_vec() })
}
/// all three verifier paths; returns the first error
fn verify_all(fixture: &aspis_prover::r0_fixture::Fixture, m: &Made) -> Result<usize, Error> {
    let hash = LegacyHashFn(HOST_HASH);
    let ck = verifier::tx1(fixture.public(), &m.public_bytes, &m.proof, verifier::SPLIT, hash, None)?;
    verifier::tx2(&m.public_bytes, &m.proof, &ck, hash, None)?;
    let packed = one_tx::pack(fixture.public(), &m.proof, hash)?;
    one_tx::verify(fixture.public(), &packed, hash, None)?;
    crate::dense::verify(fixture.public(), &m.proof, HOST_HASH).map_err(|_| Error::Relation)?;
    Ok(packed.len())
}

#[test]
fn a_round_trip_and_length_unchanged() {
    big(|| {
    for withdrawal in [false, true] {
        let f = aspis_prover::r0_fixture::prepare(withdrawal);
        let m = prove(&f, 0).unwrap();
        assert_eq!(m.proof.len(), 57_607);
        assert_eq!(verify_all(&f, &m).unwrap(), 55_815);
        println!("MUTE a withdrawal={withdrawal}: accepted by two-tx, packed, dense; compact 57,607, packed 55,815");
    }
    });
}

/// kind 0: weighted producer slot value; 1: weighted consumer slot value; 2: zero
fn force(f: &aspis_prover::r0_fixture::Fixture, kind: u8) {
    let trace = f.compiled.trace.clone();
    let append = f.public().transition().live_snapshot.next_pair_index;
    chi_hook::set(Some(Box::new(move |lambda: QM31| {
        let rows = pool_v1_pair_forest_copy_rows_v1(&trace, append, lambda).unwrap();
        let chi = match kind {
            0 => rows.iter().flat_map(|r| (0..2).filter(|&s| r.producer_weights[s] != M31::ZERO).map(|s| r.producer_values[s]).collect::<Vec<_>>()).nth(5).unwrap(),
            1 => rows.iter().flat_map(|r| (0..2).filter(|&s| r.consumer_weights[s] != M31::ZERO).map(|s| r.consumer_values[s]).collect::<Vec<_>>()).nth(5).unwrap(),
            _ => QM31::ZERO,
        };
        // the forced value is a genuine pole of the unmuted builder for kinds 0 and 1; for kind 2 an unused slot
        // (value 0, weight 0) exists on an active row, the case `no_pole` also rejected
        if kind < 2 { assert!(aspis_statement::logup::build_copy_logup_helper(&rows, chi).is_err()); }
        else { assert!(rows.iter().any(|r| (0..2).any(|s| r.producer_weights[s] == M31::ZERO && r.producer_values[s] == QM31::ZERO))); }
        chi
    })));
}

#[test]
fn b_forced_pole_proves_and_verifies() {
    big(|| {
    for withdrawal in [false, true] {
        let f = aspis_prover::r0_fixture::prepare(withdrawal);
        for (kind, name) in [(0u8, "weighted producer value"), (1, "weighted consumer value"), (2, "zero")] {
            force(&f, kind);
            // the forced chi really is a pole of the unmuted builder (kinds 0 and 1) for this lambda
            let made = prove(&f, 1 + kind);
            let made = made.unwrap_or_else(|e| { chi_hook::set(None); panic!("prover rejected at forced pole {name}: {e:?}") });
            let verdict = verify_all(&f, &made);
            chi_hook::set(None);
            assert_eq!(verdict, Ok(55_815), "verifier at forced pole {name}");
            println!("MUTE b withdrawal={withdrawal} chi forced onto {name}: no rejection, all three verifiers accept");
        }
    }
    });
}

#[test]
fn c_tampered_proofs_are_rejected() {
    big(|| {
    let f = aspis_prover::r0_fixture::prepare(false);
    let m = prove(&f, 0).unwrap();
    assert!(verify_all(&f, &m).is_ok());
    use crate::compact as c;
    let o = c::OFF_OPENINGS;
    for (name, at) in [
        ("h1 (C2 lane 26) value of the first opening", o + 480 + 3),
        ("a C1 base value of the first opening", o + 7),
        ("a sumcheck round message (semantic prefix)", c::OFF_SEMANTIC + 32 + 5 * 4 + 2),
        ("y1", c::OFF_Y1 + 100),
    ] {
        let mut bad = Made { proof: m.proof.clone(), public_bytes: m.public_bytes.clone() };
        bad.proof[at] ^= 1;
        assert!(verify_all(&f, &bad).is_err(), "{name} was accepted");
        println!("MUTE c rejected: {name}");
    }
    });
}

#[test]
fn d_a_wrong_helper_row_fails_the_muted_terminal() {
    big(|| {
    use aspis_statement::pool_v1::pair_forest_copy_terminal::{evaluate_pool_v1_pair_forest_copy_terminal_compiled_v1, PoolV1PairForestCompiledVariantV1};
    for withdrawal in [false, true] {
        let f = aspis_prover::r0_fixture::prepare(withdrawal);
        let append = f.public().transition().live_snapshot.next_pair_index;
        let variant = if withdrawal { PoolV1PairForestCompiledVariantV1::Withdrawal } else { PoolV1PairForestCompiledVariantV1::PrivateTransfer };
        let lambda = lift(123457).add(QM31 { c0: CM31::new(M31::ZERO, M31(5)), c1: CM31::new(M31(9), M31(11)) });
        let chi = lift(987651).add(QM31 { c0: CM31::new(M31(3), M31::ZERO), c1: CM31::new(M31(2), M31(4)) });
        let rows = pool_v1_pair_forest_copy_rows_v1(&f.compiled.trace, append, lambda).unwrap();
        let helper = aspis_statement::logup::build_copy_logup_helper_total(&rows, chi);
        let active: Vec<usize> = (0..1024).filter(|&r| rows[r].producer_weights.iter().chain(&rows[r].consumer_weights).any(|w| *w != M31::ZERO)).collect();
        let mut caught = 0;
        let mut honest_zero = 0;
        for &r in active.iter().take(40) {
            let point: [QM31; 10] = core::array::from_fn(|i| if (r >> (9 - i)) & 1 == 0 { QM31::ZERO } else { QM31::ONE });
            let openings: [QM31; 16] = core::array::from_fn(|col| lift(f.compiled.semantic_c1.c1[col][r].0));
            let honest = evaluate_pool_v1_pair_forest_copy_terminal_compiled_v1(&openings, helper[r], &point, lambda, chi, append, variant);
            if honest.residual.is_zero() { honest_zero += 1; }
            let wrong = evaluate_pool_v1_pair_forest_copy_terminal_compiled_v1(&openings, helper[r].add(QM31::ONE), &point, lambda, chi, append, variant);
            if !wrong.residual.is_zero() { caught += 1; }
        }
        assert_eq!(honest_zero, 40.min(active.len()));
        assert_eq!(caught, honest_zero, "a wrong h1 row must give a nonzero muted residual at a non-pole chi");
        println!("MUTE d withdrawal={withdrawal}: honest helper residual zero on {honest_zero} active rows, wrong helper nonzero on {caught} of them");
    }
    });
}
