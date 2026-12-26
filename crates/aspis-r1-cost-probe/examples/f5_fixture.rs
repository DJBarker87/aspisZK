//! Native release host verification, rank audit, and mutation-rejection check for
//! complete 95,659-byte native quintic F withdrawal and transfer proofs.

use aspis_core::digest::LegacyHashFn;
use aspis_core::field::quintic::Quintic as F;
use aspis_prover::{r0_fixture, HOST_HASH};
use aspis_r1_cost_probe::f5_format::{
    COLS, F_BYTES, OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_INACTIVE,
    OFF_NODES, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC, OFF_Y1, PROOF_BYTES,
    SEMANTIC_PREFIX_BYTES,
};
use aspis_r1_cost_probe::f5_one_tx;
use aspis_r1_cost_probe::f5_prover::prove_f5_fixture_with_ranks;
use aspis_r1_cost_probe::f5_rank::{
    check_proof_guard_f5, ranks_single_f5, round_ranks_f5,
};
use aspis_r1_cost_probe::f5_verify::PreparedF5;
use aspis_r1_cost_probe::f5_weights::PointWeightsF5;
use aspis_r1_cost_probe::transport::Variant;

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    assert!(!cfg!(debug_assertions), "run f5_fixture in release mode");
    let mode = std::env::args().nth(1).unwrap_or_else(|| "withdrawal".into());
    let withdrawal = mode == "withdrawal";
    let name = if withdrawal { "withdrawal" } else { "transfer" };
    let f = r0_fixture::prepare_with_fee(withdrawal, 37);
    let hash = LegacyHashFn(HOST_HASH);
    let path = format!("f5-{name}.bin");

    let (proof, attempt) = if std::path::Path::new(&path).exists() {
        (std::fs::read(&path).unwrap(), 0u8)
    } else {
        let (proof, ranks, attempt) =
            prove_f5_fixture_with_ranks(f.public(), &f.compiled, Variant::S2, HOST_HASH, &[1; 32])
                .expect("native F5 prover with active rank guard must succeed");
        println!("{name} proved on attempt {attempt}, joint ranks = {ranks:?}");
        std::fs::write(&path, &proof).unwrap();
        (proof, attempt)
    };

    assert_eq!(proof.len(), PROOF_BYTES);
    let check = |bytes: &[u8]| f5_one_tx::verify_unobserved(f.public(), bytes, hash);
    check(&proof).expect("complete native F5 proof must verify");

    // Independent rank audit on the verified proof
    let mut g = [F::ZERO; COLS];
    let p = PreparedF5::from_proof(f.public(), &proof, hash, &mut g).unwrap();
    let rr = round_ranks_f5(&p.point_alpha);
    assert_eq!(rr, [271, 1, 271]);
    let rj = check_proof_guard_f5(f.public(), &proof, hash).expect("joint rank guard must pass");
    let w = PointWeightsF5::new(*p.point_alpha, &p.z).unwrap();
    let (rd, rh) = ranks_single_f5(&w, &w.materialize(p.kappa), p.alpha, &p.queries);
    assert_eq!(rd[1], rd[0] + 1);
    assert_eq!(rh[1], rh[0]);

    // Check all 28 row-26 and 28 y1 OOD values lie outside M31 (nonzero higher coordinates).
    let r26_payload = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES + 5;
    let nonzero_r26 = (0..COLS)
        .filter(|&j| proof[r26_payload + F_BYTES * j + 4..r26_payload + F_BYTES * (j + 1)].iter().any(|&b| b != 0))
        .count();
    let nonzero_y1 = (0..COLS)
        .filter(|&j| proof[OFF_Y1 + F_BYTES * j + 4..OFF_Y1 + F_BYTES * (j + 1)].iter().any(|&b| b != 0))
        .count();
    assert_eq!(nonzero_r26, COLS);
    assert_eq!(nonzero_y1, COLS);

    // Comprehensive mutation-rejection suite adapted to the 5-limb 28-column F5 wire format:
    let mut mutations = 0usize;

    // 1. All 112 terminal claims in row 25: low limb (offset 0) and high limb (offset 16)
    let r25_payload = OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES - 4 * COLS * F_BYTES;
    for j in 0..(4 * COLS) {
        for off in [0usize, 16] {
            let mut changed = proof.clone();
            changed[r25_payload + F_BYTES * j + off] ^= 1;
            assert!(check(&changed).is_err(), "row25 claim {j} off {off}");
            mutations += 1;
        }
    }

    // 2. All 28 OOD endpoints in row 26 and 28 in y1 (low and high limb)
    for j in 0..COLS {
        for off in [0usize, 16] {
            let mut changed = proof.clone();
            changed[r26_payload + F_BYTES * j + off] ^= 1;
            assert!(check(&changed).is_err(), "row26 {j} off {off}");
            mutations += 1;

            let mut changed = proof.clone();
            changed[OFF_Y1 + F_BYTES * j + off] ^= 1;
            assert!(check(&changed).is_err(), "y1 {j} off {off}");
            mutations += 1;
        }
    }

    // 3. First coefficient of each of the 10 sumcheck rounds (low and high limb)
    // Offset of row 15 payload: c1_root(32) + 14*5 + 32 (c2) + 5 + 20 (mask_sum) + 5 (row 15 hdr)
    let r15_start = OFF_SEMANTIC + 32 + 14 * 5 + 32 + 5 + 20;
    for round in 0..10 {
        let pay = r15_start + round * (5 + 28 * F_BYTES) + 5;
        for off in [0usize, 16] {
            let mut changed = proof.clone();
            changed[pay + off] ^= 1;
            assert!(check(&changed).is_err(), "round {round} off {off}");
            mutations += 1;
        }
    }

    // 4. Structural offsets across every section of the proof
    for offset in [
        0,
        8,
        OFF_SEMANTIC,
        OFF_SEMANTIC + 47,
        OFF_Y1,
        OFF_INACTIVE,
        OFF_ROUND0,
        OFF_FOLDED_ROOT,
        OFF_ROUND1,
        OFF_FINAL,
        OFF_OPENINGS,
        OFF_OPENINGS + 496,
        OFF_OPENINGS + 640,
        OFF_NODES,
        OFF_CERTIFICATE,
        OFF_GEOMETRY,
        proof.len() - 1,
    ] {
        let mut changed = proof.clone();
        changed[offset] ^= 1;
        assert!(check(&changed).is_err(), "structural byte {offset}");
        mutations += 1;
    }

    // 5. Non-canonical limb (>= P) rejection in y1 and openings
    {
        let mut changed = proof.clone();
        changed[OFF_Y1..OFF_Y1 + 4].copy_from_slice(&aspis_core::field::P.to_le_bytes());
        assert!(check(&changed).is_err(), "non-canonical y1 limb");
        mutations += 1;

        let mut changed = proof.clone();
        changed[OFF_OPENINGS..OFF_OPENINGS + 4].copy_from_slice(&aspis_core::field::P.to_le_bytes());
        assert!(check(&changed).is_err(), "non-canonical opening limb");
        mutations += 1;
    }

    // 6. Truncation, extension, and altered public statement (fee 0 vs 37)
    assert!(check(&proof[..proof.len() - 1]).is_err());
    mutations += 1;
    let mut extended = proof.clone();
    extended.push(0);
    assert!(check(&extended).is_err());
    mutations += 1;
    let other = r0_fixture::prepare_with_fee(withdrawal, 0);
    assert!(f5_one_tx::verify_unobserved(other.public(), &proof, hash).is_err());
    mutations += 1;

    println!(
        "{name} VERIFIED: bytes={} attempt={} round_ranks={:?} joint_ranks={:?} D_ranks={:?} H_ranks={:?} mutations_rejected={} sha256={}",
        proof.len(),
        attempt,
        rr,
        rj,
        rd,
        rh,
        mutations,
        hex(&HOST_HASH(&[&proof])),
    );
}
