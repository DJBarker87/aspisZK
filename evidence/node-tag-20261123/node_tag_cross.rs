//! Verify-only cross check for the node-tag pin move. Reads the fixtures written by
//! `masked_fixture_gate` (`S2-<name>/proof.bin`, `public.bin`) and reports the native
//! two-transaction verdict and the dense verdict for each. Not part of any program.
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::{dense, verifier};
use std::{fs, path::Path};

fn main() {
    assert!(!cfg!(debug_assertions));
    let args: Vec<_> = std::env::args().collect();
    assert!(args.len() == 2, "usage: node_tag_cross <fixture-dir>");
    let dir = Path::new(&args[1]);
    for (withdrawal, name) in [(false, "transfer"), (true, "withdrawal")] {
        let fixture = aspis_prover::r0_fixture::prepare(withdrawal);
        let proof = fs::read(dir.join(format!("S2-{name}/proof.bin"))).unwrap();
        let public = fs::read(dir.join(format!("S2-{name}/public.bin"))).unwrap();
        let encoded = aspis_statement::pool_v1::encode_pool_v1_pair_forest_terminal_statement_v1(&fixture.statement).unwrap();
        let native = verifier::tx1(fixture.public(), &public, &proof, verifier::SPLIT, LegacyHashFn(HOST_HASH), None)
            .and_then(|c| verifier::tx2(&public, &proof, &c, LegacyHashFn(HOST_HASH), None));
        let prover_public_len = fixture.public().public_bytes().unwrap().len();
        let dense_verdict = dense::verify(fixture.public(), &proof, HOST_HASH);
        println!(
            "{name}: prover_public_bytes_P={} encoded_statement_bytes={} statement_matches_fixture={} proof_bytes={} native={:?} dense={:?}",
            prover_public_len, public.len(), public == encoded.as_slice(), proof.len(), native, dense_verdict
        );
    }
}
