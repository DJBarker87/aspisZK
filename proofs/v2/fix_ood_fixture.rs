use aspis_core::{
    circle::{
        wide_circle_point_from_parameter, wide_ood_circle_point_from_parameter, CirclePointError,
    },
    digest::{Digest32, LegacyHashFn},
    field::{CM31, M31, QM31, WideExact as E},
};
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::{
    compact, prover, sampler, transport::Variant, verifier::candidate::one_tx,
};

#[derive(Clone, Copy)]
struct SyntheticRedrawHash {
    bad_attempts: u8,
}

impl Digest32 for SyntheticRedrawHash {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        // When called by wide_circle_sample with [absorbed, &[1, counter]],
        // return all-zero (t = 0 in CM31) for counter < bad_attempts, else a valid hash.
        if parts.len() == 2 && parts[1].len() == 2 && parts[1][0] == 1 {
            let counter = parts[1][1];
            if counter < self.bad_attempts {
                return [0u8; 32];
            }
        }
        HOST_HASH(parts)
    }
}

fn check_ood_sampler_properties() {
    // 1. Poles ±i give SingularParameter.
    let i_val = E::from_qm31(QM31::from_cm31(CM31::new(M31::ZERO, M31::ONE)));
    let neg_i = E::ZERO.sub(i_val);
    assert_eq!(
        wide_circle_point_from_parameter(i_val),
        Err(CirclePointError::SingularParameter)
    );
    assert_eq!(
        wide_ood_circle_point_from_parameter(i_val),
        Err(CirclePointError::SingularParameter)
    );
    assert_eq!(
        wide_ood_circle_point_from_parameter(neg_i),
        Err(CirclePointError::SingularParameter)
    );
    // 2. Non-singular CM31 parameters give ParameterInCm31Subfield.
    let cm = E::from_qm31(QM31::from_cm31(CM31::new(M31(17), M31(29))));
    assert!(wide_circle_point_from_parameter(cm).is_ok());
    assert_eq!(
        wide_ood_circle_point_from_parameter(cm),
        Err(CirclePointError::ParameterInCm31Subfield)
    );
    // 3. Elements in E \ CM31 succeed and lie on x^2 + y^2 = 1.
    let t = E::from_limbs([17, 29, 43, 71, 89, 101, 131, 157]).unwrap();
    let pt = wide_ood_circle_point_from_parameter(t).unwrap();
    assert_eq!(pt.x.square().add(pt.y.square()), E::ONE);
    assert_ne!(pt.x.c1(), QM31::ZERO);

    // 4. Counter-based redraw advances deterministically and exhausts cleanly with None.
    let absorbed = [0x5au8; 32];
    let (pt0, c0) = sampler::wide_circle_sample(SyntheticRedrawHash { bad_attempts: 0 }, &absorbed)
        .expect("attempt 0 succeeds");
    assert_eq!(c0, 0);
    assert_eq!(pt0.x.square().add(pt0.y.square()), E::ONE);

    let (pt3, c3) = sampler::wide_circle_sample(SyntheticRedrawHash { bad_attempts: 3 }, &absorbed)
        .expect("attempt 3 succeeds");
    assert_eq!(c3, 3);
    assert_eq!(pt3.x.square().add(pt3.y.square()), E::ONE);
    assert_ne!(pt0, pt3);

    assert_eq!(
        sampler::wide_circle_sample(
            SyntheticRedrawHash {
                bad_attempts: sampler::OOD_MAX_ATTEMPTS
            },
            &absorbed
        ),
        None
    );
}

fn main() {
    assert!(!cfg!(debug_assertions));
    check_ood_sampler_properties();
    let mode = std::env::args().nth(1).unwrap();
    let withdrawal = mode == "withdrawal";
    let name = if withdrawal { "withdrawal" } else { "transfer" };
    let f = r0_fixture::prepare_with_fee(withdrawal, 37);
    let hash = LegacyHashFn(HOST_HASH);
    let path = format!("ood-{name}.compact");
    let raw = if std::path::Path::new(&path).exists() {
        std::fs::read(&path).unwrap()
    } else {
        let raw = prover::prove_point_fixture(f.public(), &f.compiled, Variant::S2, HOST_HASH, &[1; 32])
            .unwrap();
        std::fs::write(&path, &raw).unwrap();
        raw
    };
    assert_eq!(raw.len(), 102967);
    let proof = one_tx::pack(f.public(), &raw, hash).unwrap();
    assert_eq!(proof.len(), 103691);
    let check = |bytes: &[u8]| one_tx::verify_unobserved(f.public(), bytes, hash);
    check(&proof).unwrap();

    // Verify all 29 row-26 endpoints and all 29 y1 endpoints have nonzero high halves.
    let row26_payload = compact::OFF_SEMANTIC + compact::COMPACT_SEMANTIC - 29 * 32;
    let nonzero_r26 = (0..29)
        .filter(|&j| proof[row26_payload + 32 * j + 16..row26_payload + 32 * j + 32].iter().any(|&b| b != 0))
        .count();
    let nonzero_y1 = (0..29)
        .filter(|&j| proof[compact::OFF_Y1 + 32 * j + 16..compact::OFF_Y1 + 32 * j + 32].iter().any(|&b| b != 0))
        .count();
    assert_eq!(nonzero_r26, 29, "expected all 29 row-26 OOD values in E \\ K");
    assert_eq!(nonzero_y1, 29, "expected all 29 y1 OOD values in E \\ K");

    // Mutation checks: all 116 terminal claims (both halves), all 29 row-26 endpoints (both halves),
    // all 29 y1 endpoints (both halves), structural bytes, truncation, and different fee.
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
    println!(
        "{name} verified {} bytes (compact {}), nonzero high halves r26={}/29 y1={}/29, rejected {} changes, digest {:02x?}",
        proof.len(),
        raw.len(),
        nonzero_r26,
        nonzero_y1,
        count + 2,
        HOST_HASH(&[&proof])
    );
    std::fs::write(format!("ood-{name}.bin"), proof).unwrap();
}
