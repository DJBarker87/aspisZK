//! Throwaway measurement (branch codex/smoke-efield-20261208): prover wall time on the page path:
//! feature `release-quick`, `NonDegenerateCheck`, fresh attempt secrets and in-memory nonce store per run.
//! usage: efield_timing_quick [runs]
use aspis_core::digest::LegacyHashFn;
use aspis_prover::{state_only_entropy::StateOnlyAttemptSecrets, state_only_hiding::InMemoryStateOnlyMaskNonceStore, HOST_HASH};
use aspis_r1_cost_probe::{prover, transport::Variant};

fn main() {
    assert!(!cfg!(debug_assertions), "release build required");
    let runs: usize = std::env::args().nth(1).map(|s| s.parse().unwrap()).unwrap_or(3);
    for withdrawal in [false, true] {
        let fixture = aspis_prover::r0_fixture::prepare(withdrawal);
        let mut times = Vec::new();
        let mut len = 0;
        for run in 0..runs {
            let mut n = [0u8; 32]; n[0] = run as u8 + 1; n[1] = withdrawal as u8;
            let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(n, [run as u8 + 7; 32], [run as u8 + 9; 32]);
            let mut store = InMemoryStateOnlyMaskNonceStore::default();
            let t = std::time::Instant::now();
            let (proof, _) = prover::prove_masked_attempt_timed_with_digest(fixture.public(), &fixture.compiled, Variant::S2, LegacyHashFn(HOST_HASH), attempt, &mut store, &mut prover::NonDegenerateCheck).unwrap();
            times.push(t.elapsed().as_secs_f64());
            len = proof.len();
        }
        println!("withdrawal={withdrawal} quick_prove_seconds={times:?} compact_bytes={len}");
    }
}
