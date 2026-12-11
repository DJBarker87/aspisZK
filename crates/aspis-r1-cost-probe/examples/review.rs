//! Host timing of the verifier on public test data.
#[cfg(feature = "r1p-check")]
fn main() {
    use aspis_core::digest::LegacyHashFn;
    use aspis_prover::{r0_fixture::statement_public, HOST_HASH};
    use aspis_r1_cost_probe::verifier::candidate::one_tx::verify_unobserved;
    use aspis_statement::pool_v1::decode_pool_v1_pair_forest_terminal_statement_v1 as decode;
    use std::{hint::black_box, time::Instant};

    for (name, other) in [("transfer", "withdrawal"), ("withdrawal", "transfer")] {
        let read = |file| std::fs::read(format!("review/{file}")).unwrap();
        let proof = read(format!("{name}.packed.bin"));
        let statement = decode(&read(format!("{name}.public.bin"))).unwrap();
        let wrong = decode(&read(format!("{other}.public.bin"))).unwrap();
        let verify =
            |s, bytes| verify_unobserved(statement_public(s), bytes, LegacyHashFn(HOST_HASH));
        assert_eq!(proof.len(), 55_815);
        verify(&statement, &proof).unwrap();
        assert!(verify(&wrong, &proof).is_err());
        assert!(verify(&statement, &proof[..proof.len() - 1]).is_err());
        let mut changed = proof.clone();
        changed[24000] ^= 1;
        assert!(verify(&statement, &changed).is_err());
        let mut times = [0; 31];
        for t in &mut times {
            let start = Instant::now();
            verify(black_box(&statement), black_box(&proof)).unwrap();
            *t = start.elapsed().as_micros();
        }
        times.sort_unstable();
        println!("PASS {name}, 55,815 bytes accepted, wrong statement, truncation and bit flip rejected. Host median {} µs (31 runs)", times[15]);
    }
}

#[cfg(not(feature = "r1p-check"))]
fn main() {
    panic!("Use ./review.sh with the review features enabled");
}
