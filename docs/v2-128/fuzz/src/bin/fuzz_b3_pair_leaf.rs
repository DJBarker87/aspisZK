//! Differential and invariant fuzzer for Aspis V2-PIN-5R Option B3 pair-leaf
//! occupancy and Faerie Gold D1 salt derivation.
//!
//! Covers:
//!   - `pair_leaf_compress_24` vs independent raw `permute24` state construction
//!     `[first(10), second(10), 0, 0, second_occupied, 0x4153_1006]`
//!   - `PairLeafWitness24::{single_output, two_outputs, leaf_digest}`
//!   - Zero-commitment acceptance (`cm[9] == 0` and all-zero `[0; 10]`, `delta = 0`)
//!   - Explicit occupancy separation (`(first, zero, false) != (first, zero, true)`)
//!   - Domain separation from `merkle_node_compress_24` (`0x4153_1006` vs `0x4153_1005`)
//!   - `derive_deposit_salt_24` and `is_valid_deposit_position_24` boundaries
//!   - `derive_output_salts_24` vs parallel `DOMAIN_CHANGE_SALT` (`0x4153_0007`) and
//!     `DOMAIN_RECIPIENT_SALT` (`0x4153_0008`) squeezes with `T[10..14] || T[0..6]`
//!   - `note_commitment_24` (including B3 `value == 0` change notes) and `derive_nullifier_24`
//!   - `IncrementalMerkleTree24::append_one` on B3 leaves vs direct 20-level root fold
//!     and `PAIR_EMPTY_ROOTS_24` recurrence

use aspis_core::field::{M31, P};
use aspis_statement::pool_v1::f5w24_types::{
    IncrementalMerkleTree24, PairLeafWitness24, PAIR_CAPACITY_24, TREE_DEPTH_24,
};
use aspis_statement::poseidon2::MERKLE_NODE_COMPRESSION_V3_TWEAK;
use aspis_statement::poseidon24::{
    derive_deposit_salt_24, derive_nullifier_24, derive_nullifier_state_24,
    derive_output_salts_24, digest24_canonical, hash_fields_24, is_valid_deposit_position_24,
    merkle_node_compress_24, note_commitment_24, pair_forest_global_root_24,
    pair_leaf_compress_24, permute24, Digest24, DOMAIN_CHANGE_SALT, DOMAIN_DEPOSIT_SALT,
    DOMAIN_RECIPIENT_SALT, PAIR_EMPTY_ROOTS_24, PAIR_LEAF_COMPRESSION_TWEAK,
};
use aspis_statement::VALUE_LIMIT;
use aspis_v2_fuzz::rng::{save_crash, Coverage, FuzzConfig, Rng};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

const ZERO_DIGEST: Digest24 = [M31::ZERO; 10];

fn sample_digest(rng: &mut Rng, cov: &mut Coverage) -> Digest24 {
    match rng.usize(16) {
        0 => {
            cov.mark(0);
            ZERO_DIGEST
        }
        1 => {
            // B3 previously-refused sentinel shape: cm[9] == 0 with nonzero lower limbs
            cov.mark(1);
            let mut d: Digest24 = core::array::from_fn(|_| M31(rng.canonical_m31()));
            d[9] = M31::ZERO;
            d
        }
        2 => {
            cov.mark(2);
            [M31(P - 1); 10]
        }
        3 => {
            cov.mark(3);
            let mut d = ZERO_DIGEST;
            d[0] = M31::ONE;
            d
        }
        4 => {
            cov.mark(4);
            let mut d = ZERO_DIGEST;
            d[9] = M31(P - 1);
            d
        }
        _ => {
            cov.mark(5);
            core::array::from_fn(|_| M31(rng.canonical_m31()))
        }
    }
}

fn ref_pair_leaf_compress(first: &Digest24, second: &Digest24, second_occupied: bool) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(first);
    st[10..20].copy_from_slice(second);
    st[20] = M31::ZERO;
    st[21] = M31::ZERO;
    st[22] = if second_occupied { M31::ONE } else { M31::ZERO };
    st[23] = M31(0x4153_1006);
    permute24(&mut st);
    core::array::from_fn(|i| st[i])
}

fn ref_merkle_compress(left: &Digest24, right: &Digest24) -> Digest24 {
    let mut st = [M31::ZERO; 24];
    st[..10].copy_from_slice(left);
    st[10..20].copy_from_slice(right);
    st[23] = MERKLE_NODE_COMPRESSION_V3_TWEAK;
    permute24(&mut st);
    core::array::from_fn(|i| st[i])
}

fn ref_packed_salt(st: &[M31; 24], domain: M31) -> Digest24 {
    let mut s = *st;
    s[0] = s[0].add(domain);
    permute24(&mut s);
    let mut out = [M31::ZERO; 10];
    out[..4].copy_from_slice(&s[10..14]);
    out[4..10].copy_from_slice(&s[..6]);
    out
}

fn main() {
    let cfg = FuzzConfig::from_args(200_000, 1800, 0xB3B3_D1D1_0005_0005);
    let mut rng = Rng::from_seed(cfg.seed);
    let mut cov = Coverage::new(20);

    // Verify static domain constants and empty-root recurrence once up front.
    assert_eq!(DOMAIN_DEPOSIT_SALT, M31(0x4153_0006));
    assert_eq!(DOMAIN_CHANGE_SALT, M31(0x4153_0007));
    assert_eq!(DOMAIN_RECIPIENT_SALT, M31(0x4153_0008));
    assert_eq!(PAIR_LEAF_COMPRESSION_TWEAK, M31(0x4153_1006));
    assert_eq!(MERKLE_NODE_COMPRESSION_V3_TWEAK, M31(0x4153_1005));
    assert_eq!(PAIR_EMPTY_ROOTS_24[0], ZERO_DIGEST);
    for level in 0..TREE_DEPTH_24 {
        let r = PAIR_EMPTY_ROOTS_24[level];
        assert_eq!(
            PAIR_EMPTY_ROOTS_24[level + 1],
            ref_merkle_compress(&r, &r),
            "PAIR_EMPTY_ROOTS_24 recurrence mismatch at level {level}"
        );
    }
    cov.mark(6);

    let start = Instant::now();
    let mut execs: u64 = 0;
    let mut crashes: u64 = 0;
    let mut zero_cm_checks: u64 = 0;
    let mut occ_sep_checks: u64 = 0;
    let mut d1_salt_checks: u64 = 0;
    let mut tree_append_checks: u64 = 0;
    let mut rolling_tree = IncrementalMerkleTree24::empty();

    while execs < cfg.execs && start.elapsed().as_secs() < cfg.max_secs {
        let first = sample_digest(&mut rng, &mut cov);
        let second = sample_digest(&mut rng, &mut cov);
        let occ = rng.bool();
        let lane_raw = rng.next_u8();
        let idx_raw = match rng.usize(8) {
            0 => 0u64,
            1 => 1,
            2 => PAIR_CAPACITY_24 - 1,
            3 => PAIR_CAPACITY_24,
            4 => u64::MAX,
            _ => rng.next_u64() % (PAIR_CAPACITY_24 + 64),
        };
        let value = match rng.usize(6) {
            0 => 0u32, // B3 zero-value change note
            1 => 1,
            2 => 37,
            3 => VALUE_LIMIT - 1,
            _ => rng.next_u32() % VALUE_LIMIT,
        };
        let asset_id = M31(if rng.bool() { 0 } else { 1 });

        let res = catch_unwind(AssertUnwindSafe(|| {
            // 1. Differential pair_leaf_compress_24 vs raw permute24 state.
            let got = pair_leaf_compress_24(&first, &second, occ);
            let exp = ref_pair_leaf_compress(&first, &second, occ);
            assert!(digest24_canonical(&got), "non-canonical pair leaf digest");
            assert_eq!(got, exp, "pair_leaf_compress_24 mismatch");

            // 2. PairLeafWitness24 constructors and occupancy bit consistency.
            let w_single = PairLeafWitness24::single_output(first)
                .expect("canonical single_output rejected");
            assert_eq!(w_single.second_occupied, M31::ZERO);
            assert_eq!(w_single.second_commitment, ZERO_DIGEST);
            let leaf_single = w_single.leaf_digest();
            assert_eq!(leaf_single, ref_pair_leaf_compress(&first, &ZERO_DIGEST, false));

            let w_two = PairLeafWitness24::two_outputs(first, ZERO_DIGEST)
                .expect("canonical two_output with zero second rejected");
            assert_eq!(w_two.second_occupied, M31::ONE);
            let leaf_two_zero = w_two.leaf_digest();
            assert_eq!(leaf_two_zero, ref_pair_leaf_compress(&first, &ZERO_DIGEST, true));

            // Explicit occupancy separation: single-slot vs occupied zero-second slot.
            assert_ne!(
                leaf_single, leaf_two_zero,
                "B3 occupancy collision between empty and occupied zero second slot"
            );
            occ_sep_checks += 1;
            cov.mark(7);

            // Domain separation between pair-leaf compression (0x4153_1006) and node compression (0x4153_1005).
            let node_same = merkle_node_compress_24(&first, &second);
            assert_eq!(node_same, ref_merkle_compress(&first, &second));
            assert_ne!(got, node_same, "pair_leaf_compress collided with merkle_node_compress");
            cov.mark(8);

            if first[9] == M31::ZERO || second[9] == M31::ZERO {
                let w_pair = PairLeafWitness24::two_outputs(first, second)
                    .expect("B3 rejected canonical zero-msb commitment");
                assert_eq!(w_pair.leaf_digest(), ref_pair_leaf_compress(&first, &second, true));
                zero_cm_checks += 1;
                cov.mark(9);
            }

            // 3. Reject non-canonical limbs in PairLeafWitness24 constructors.
            if (execs & 7) == 0 {
                let mut bad = first;
                bad[(execs as usize / 8) % 10] = match ((execs / 80) % 3) as usize {
                    0 => M31(P),
                    1 => M31(P + 1),
                    _ => M31(u32::MAX),
                };
                assert!(PairLeafWitness24::single_output(bad).is_err());
                assert!(PairLeafWitness24::two_outputs(bad, second).is_err());
                assert!(PairLeafWitness24::two_outputs(first, bad).is_err());
                cov.mark(10);
            }

            // 4. AS2D v2 deposit salt position checks and derivation.
            let valid_pos = is_valid_deposit_position_24(lane_raw, idx_raw);
            assert_eq!(
                valid_pos,
                usize::from(lane_raw) < 8 && idx_raw < PAIR_CAPACITY_24
            );
            if valid_pos {
                let ds = derive_deposit_salt_24(lane_raw, idx_raw);
                let ds_ref = hash_fields_24(
                    DOMAIN_DEPOSIT_SALT,
                    &[M31(u32::from(lane_raw)), M31(idx_raw as u32)],
                );
                assert!(digest24_canonical(&ds));
                assert_eq!(ds, ds_ref, "derive_deposit_salt_24 mismatch");
                cov.mark(11);
            } else {
                cov.mark(12);
            }

            // 5. Faerie Gold D1 parallel output-salt squeezes and B3 note commitments.
            if (execs & 3) == 0 {
                let nf_state = derive_nullifier_state_24(&first, &second);
                let nf = derive_nullifier_24(&first, &second);
                assert!(digest24_canonical(&nf));
                assert_eq!(nf, core::array::from_fn(|i| nf_state[i]));

                let (chg_salt, rec_salt) = derive_output_salts_24(&first, &second);
                assert!(digest24_canonical(&chg_salt));
                assert!(digest24_canonical(&rec_salt));
                assert_eq!(chg_salt, ref_packed_salt(&nf_state, DOMAIN_CHANGE_SALT));
                assert_eq!(rec_salt, ref_packed_salt(&nf_state, DOMAIN_RECIPIENT_SALT));
                assert_ne!(chg_salt, rec_salt, "D1 parallel squeezes collided");

                let cm = note_commitment_24(&first, value, asset_id, &chg_salt);
                assert!(digest24_canonical(&cm));
                if value == 0 {
                    cov.mark(13);
                } else {
                    cov.mark(14);
                }
                d1_salt_checks += 1;
            }

            // 6. IncrementalMerkleTree24 append_one on B3 leaves and global root fold.
            if (execs & 15) == 0 {
                if rolling_tree.next_leaf_index >= 128 {
                    rolling_tree = IncrementalMerkleTree24::empty();
                    cov.mark(15);
                }
                let (next_tree, slot) = rolling_tree
                    .append_one(got)
                    .expect("append_one failed below capacity");
                assert_eq!(slot, rolling_tree.next_leaf_index);
                assert!(next_tree.validate().is_ok());
                let enc = next_tree.encode();
                let dec = IncrementalMerkleTree24::decode(&enc).expect("tree round-trip decode");
                assert_eq!(dec, next_tree);
                rolling_tree = next_tree;

                if (execs & 255) == 0 {
                    let lane_roots: [Digest24; 8] = core::array::from_fn(|i| {
                        if i == (lane_raw as usize & 7) {
                            rolling_tree.root
                        } else {
                            PAIR_EMPTY_ROOTS_24[TREE_DEPTH_24]
                        }
                    });
                    let g = pair_forest_global_root_24(&lane_roots);
                    assert!(digest24_canonical(&g));
                    cov.mark(16);
                }
                tree_append_checks += 1;
                cov.mark(17);
            }
            cov.mark(19);
        }));

        if res.is_err() {
            crashes += 1;
            let mut witness = Vec::with_capacity(96);
            for l in &first {
                witness.extend_from_slice(&l.0.to_le_bytes());
            }
            for l in &second {
                witness.extend_from_slice(&l.0.to_le_bytes());
            }
            witness.push(u8::from(occ));
            witness.push(lane_raw);
            witness.extend_from_slice(&idx_raw.to_le_bytes());
            witness.extend_from_slice(&value.to_le_bytes());
            let _ = save_crash(&cfg.crash_dir, &format!("b3_crash_{crashes}"), &witness);
            break;
        }
        execs += 1;
    }

    let elapsed = start.elapsed().as_secs_f64();
    let rate = if elapsed > 0.0 { execs as f64 / elapsed } else { 0.0 };
    let json = format!(
        "{{\n  \"target\": \"fuzz_b3_pair_leaf\",\n  \"seed\": {},\n  \"execs\": {},\n  \"elapsed_secs\": {:.3},\n  \"execs_per_sec\": {:.1},\n  \"zero_cm_checks\": {},\n  \"occ_sep_checks\": {},\n  \"d1_salt_checks\": {},\n  \"tree_append_checks\": {},\n  \"coverage_buckets_hit\": {},\n  \"coverage_buckets_total\": {},\n  \"crashes\": {}\n}}\n",
        cfg.seed,
        execs,
        elapsed,
        rate,
        zero_cm_checks,
        occ_sep_checks,
        d1_salt_checks,
        tree_append_checks,
        cov.hit_count(),
        cov.total(),
        crashes
    );
    if let Some(path) = cfg.json_out {
        std::fs::write(&path, &json).expect("write json");
    }
    print!("{json}");
    if crashes > 0 {
        std::process::exit(1);
    }
}
