use aspis_core::{
    digest::LegacyHashFn,
    field::{WideExact as E},
};
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::{
    compact, mask_five, prover, transport::Variant, verifier::candidate::one_tx,
};

fn main() {
    assert!(!cfg!(debug_assertions));
    let mode = std::env::args().nth(1).unwrap();
    let withdrawal = mode == "withdrawal";
    let name = if withdrawal { "withdrawal" } else { "transfer" };
    let f = r0_fixture::prepare_with_fee(withdrawal, 37);
    let hash = LegacyHashFn(HOST_HASH);
    let path = format!("fix2-{name}.compact");
    let raw = if std::path::Path::new(&path).exists() {
        std::fs::read(&path).unwrap()
    } else {
        // prove_point_fixture now runs the repaired 562-entry mask_five::hiding_rank guard
        // internally before publishing; Ok proves the guard passes on the first attempt.
        let raw = prover::prove_point_fixture(f.public(), &f.compiled, Variant::S2, HOST_HASH, &[1; 32])
            .expect("repaired prover with mask_five guard must succeed on seed [1; 32]");
        std::fs::write(&path, &raw).unwrap();
        raw
    };
    assert_eq!(raw.len(), 102967);
    mask_five::check_compact(f.public(), &raw, hash)
        .expect("repaired compact fixture must pass mask_five::check_compact");

    let proof = one_tx::pack(f.public(), &raw, hash).unwrap();
    assert_eq!(proof.len(), 103691);
    let check = |bytes: &[u8]| one_tx::verify_unobserved(f.public(), bytes, hash);
    check(&proof).unwrap();

    // Verify all 29 row-26 and 29 y1 OOD values have nonzero high halves.
    let row26_payload = compact::OFF_SEMANTIC + compact::COMPACT_SEMANTIC - 29 * 32;
    let nonzero_r26 = (0..29)
        .filter(|&j| {
            proof[row26_payload + 32 * j + 16..row26_payload + 32 * j + 32]
                .iter()
                .any(|&b| b != 0)
        })
        .count();
    let nonzero_y1 = (0..29)
        .filter(|&j| {
            proof[compact::OFF_Y1 + 32 * j + 16..compact::OFF_Y1 + 32 * j + 32]
                .iter()
                .any(|&b| b != 0)
        })
        .count();
    assert_eq!(nonzero_r26, 29);
    assert_eq!(nonzero_y1, 29);

    let at_r25 = compact::OFF_SEMANTIC + 9181 + 5;
    let mut count = 0usize;
    for j in 0..116 {
        for offset in [0, 16] {
            let mut changed = proof.clone();
            changed[at_r25 + 32 * j + offset] ^= 1;
            assert!(check(&changed).is_err(), "claim {j} offset {offset}");
            count += 1;
        }
    }
    for j in 0..29 {
        for offset in [0, 16] {
            let mut changed = proof.clone();
            changed[row26_payload + 32 * j + offset] ^= 1;
            assert!(check(&changed).is_err(), "row26 {j} offset {offset}");
            count += 1;
        }
    }
    for j in 0..29 {
        for offset in [0, 16] {
            let mut changed = proof.clone();
            changed[compact::OFF_Y1 + 32 * j + offset] ^= 1;
            assert!(check(&changed).is_err(), "y1 {j} offset {offset}");
            count += 1;
        }
    }
    for offset in [
        0,
        compact::OFF_SEMANTIC,
        compact::OFF_SEMANTIC + 47,
        compact::OFF_Y1,
        compact::OFF_INACTIVE,
        compact::OFF_ROUND0,
        compact::OFF_FOLDED_ROOT,
        compact::OFF_ROUND1,
        compact::OFF_FINAL,
        compact::OFF_OPENINGS,
        compact::OFF_NODES,
        one_tx::format::OFF_CERTIFICATE,
        proof.len() - 1,
    ] {
        let mut changed = proof.clone();
        changed[offset] ^= 1;
        assert!(check(&changed).is_err(), "byte {offset}");
        count += 1;
    }
    assert!(check(&proof[1..]).is_err());
    let other = r0_fixture::prepare_with_fee(withdrawal, 0);
    assert!(one_tx::verify_unobserved(other.public(), &proof, hash).is_err());
    let _ = E::ZERO;
    println!(
        "{name} verified {} bytes (compact {}), guard PASSED, rejected {} changes, digest {:02x?}",
        proof.len(),
        raw.len(),
        count + 2,
        HOST_HASH(&[&proof])
    );
    std::fs::write(format!("fix2-{name}.bin"), proof).unwrap();
}
