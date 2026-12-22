// Run against the extended 17-query candidate and two public fixture statements.
use aspis_core::digest::LegacyHashFn;
use aspis_prover::HOST_HASH;
use aspis_r1_cost_probe::verifier::candidate::one_tx::verify_unobserved;
use aspis_statement::pool_v1::{
    decode_pool_v1_pair_forest_terminal_statement_v1 as decode,
    POOL_V1_PAIR_FOREST_TERMINAL_STATEMENT_BYTES as N,
};
use std::{fs, path::Path};

fn main() {
    let path = std::env::args_os().nth(1).expect("fixture directory");
    let read = |name: &str| fs::read(Path::new(&path).join(name)).unwrap();
    let transfer = read("transfer.bin");
    let withdrawal = read("withdrawal.bin");
    for (name, data, other) in [
        ("SOL transfer", &transfer, &withdrawal),
        ("SPL withdrawal", &withdrawal, &transfer),
    ] {
        let (public, proof) = data.split_at(N);
        assert_eq!(proof.len(), 96_411);
        let statement = decode(public).unwrap();
        let wrong = decode(&other[..N]).unwrap();
        let check = |bytes: &[u8]| {
            verify_unobserved(statement.semantic_public(), bytes, LegacyHashFn(HOST_HASH))
        };
        check(proof).expect("original proof");
        assert!(verify_unobserved(wrong.semantic_public(), proof, LegacyHashFn(HOST_HASH)).is_err());
        assert!(check(&proof[..proof.len() - 1]).is_err());
        let mut changed = proof.to_vec();
        let certificate = proof.len() - 17 * 20 - 384;
        for offset in [0, 16, 10_055, 10_055 + 17 * 832, certificate, certificate + 384, proof.len()-1] {
            changed[offset] ^= 1;
            assert!(check(&changed).is_err(), "accepted change at {offset}");
            changed[offset] ^= 1;
        }
        println!("{name} passed, {} proof bytes, 9 negative checks passed", proof.len());
    }
}
