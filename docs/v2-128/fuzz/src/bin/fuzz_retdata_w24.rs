//! Mutation fuzzer for ASR24V01 return-data parsing, binding verification,
//! IncrementalMerkleTree24 decoding/validation, and lane-derivation helpers.
//!
//! Covers:
//!   - PairForestTerminalResult24::decode + encode round-trip (exact 888 B)
//!   - IncrementalMerkleTree24::decode / validate / append_one
//!   - terminal_result_binding_hash_24 + verify_return_data_w24-equivalent check
//!   - pair_forest_deposit_lane_24 and pair_forest_output_lane_24
//!   - PairForestLaneState24::decode / encode round-trip

use aspis_statement::pool_v1::f5w24_types::{
    pair_forest_deposit_lane_24, pair_forest_output_lane_24, terminal_result_binding_hash_24,
    IncrementalMerkleTree24, PairForestLaneState24, PairForestTerminalResult24, MAGIC_RESULT_24,
    PAIR_CAPACITY_24, TERMINAL_RESULT_24_BYTES, TREE_DEPTH_24, TREE_STATE_24_BYTES,
};
use aspis_statement::poseidon24::{digest24_canonical, encode_digest24_canonical, Digest24, PAIR_EMPTY_ROOTS_24};
use aspis_v2_fuzz::rng::{load_corpus, minimize_bytes, mutate_bytes, save_crash, Coverage, FuzzConfig, Rng};
use sha2::{Digest as _, Sha256};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

fn sha256_slices(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

fn check_retdata(bytes: &[u8], expected_binding: &[u8; 32], live_seq: u64, cov: &mut Coverage) {
    // 1. PairForestTerminalResult24::decode + strict round-trip
    match PairForestTerminalResult24::decode(bytes) {
        Err(()) => {
            if bytes.len() != TERMINAL_RESULT_24_BYTES {
                cov.mark(0);
            } else if &bytes[0..8] != MAGIC_RESULT_24 {
                cov.mark(1);
            } else {
                cov.mark(2);
            }
        }
        Ok(res) => {
            cov.mark(3);
            assert_eq!(bytes.len(), TERMINAL_RESULT_24_BYTES, "accepted wrong length");
            assert_eq!(&bytes[0..8], MAGIC_RESULT_24, "accepted wrong magic");
            assert!(res.afterstate.next_pair_index <= PAIR_CAPACITY_24, "capacity overflow");
            assert!(digest24_canonical(&res.afterstate.next_root), "non-canonical root");
            for f in &res.afterstate.next_frontier {
                assert!(digest24_canonical(f), "non-canonical frontier");
            }
            // Canonical round-trip
            let re = res.encode();
            assert_eq!(&re[..], bytes, "ASR24V01 encode(decode(b)) != b");

            // Mirror verify_return_data_w24 acceptance predicate
            let binding_ok = res.binding_hash == *expected_binding;
            let seq_ok = live_seq.checked_add(1) == Some(res.afterstate.next_pair_index);
            if binding_ok && seq_ok {
                cov.mark(4);
                let lane_after = PairForestLaneState24 {
                    master: [7u8; 32],
                    lane_id: 3,
                    bump: 254,
                    tree: IncrementalMerkleTree24 {
                        next_leaf_index: res.afterstate.next_pair_index,
                        root: res.afterstate.next_root,
                        frontier: res.afterstate.next_frontier,
                    },
                };
                let enc_lane = lane_after.encode();
                let dec_lane = PairForestLaneState24::decode(&enc_lane)
                    .expect("valid lane afterstate failed decode");
                assert_eq!(dec_lane, lane_after);
            } else if !binding_ok {
                cov.mark(5);
            } else {
                cov.mark(6);
            }
        }
    }

    // 2. Also exercise IncrementalMerkleTree24::decode on the afterstate slice or raw bytes
    let tree_slice = if bytes.len() >= 40 + TREE_STATE_24_BYTES {
        &bytes[40..40 + TREE_STATE_24_BYTES]
    } else {
        bytes
    };
    match IncrementalMerkleTree24::decode(tree_slice) {
        Err(()) => {
            cov.mark(7);
        }
        Ok(tree) => {
            cov.mark(8);
            assert!(tree.validate().is_ok());
            assert_eq!(&tree.encode()[..], tree_slice, "tree encode(decode(b)) != b");
            let leaf: Digest24 = PAIR_EMPTY_ROOTS_24[0];
            match tree.append_one(leaf) {
                Ok((next, idx)) => {
                    cov.mark(9);
                    assert_eq!(idx, tree.next_leaf_index);
                    assert_eq!(next.next_leaf_index, tree.next_leaf_index + 1);
                    assert!(next.validate().is_ok());
                }
                Err(()) => {
                    assert_eq!(tree.next_leaf_index, PAIR_CAPACITY_24);
                    cov.mark(10);
                }
            }
            let _ = pair_forest_deposit_lane_24(&tree.root);
            let _ = pair_forest_output_lane_24(&tree.root);
        }
    }
}

fn build_seed_corpus() -> (Vec<Vec<u8>>, [u8; 32], u64) {
    let profile = [0x11u8; 32];
    let release = [0x22u8; 32];
    let pool = [0x33u8; 32];
    let domain = [0x44u8; 32];
    let pay = [0x55u8; 316];
    let live_seq = 12u64;
    let binding = terminal_result_binding_hash_24(
        sha256_slices,
        &profile,
        &release,
        &pool,
        &domain,
        3,
        0,
        live_seq,
        &pay,
    );

    let empty = IncrementalMerkleTree24::empty();
    let (after1, _) = empty.append_one(PAIR_EMPTY_ROOTS_24[1]).unwrap();
    let valid_res = PairForestTerminalResult24 {
        binding_hash: binding,
        afterstate: aspis_statement::pool_v1::f5w24_types::PairVerifiedAfterstate24 {
            next_pair_index: live_seq + 1,
            next_root: after1.root,
            next_frontier: after1.frontier,
        },
    };
    let mut seeds = Vec::new();
    seeds.push(valid_res.encode().to_vec());

    // Capacity boundary (next_pair_index == PAIR_CAPACITY_24)
    let mut cap_res = valid_res;
    cap_res.afterstate.next_pair_index = PAIR_CAPACITY_24;
    seeds.push(cap_res.encode().to_vec());

    // Over-capacity (PAIR_CAPACITY_24 + 1)
    let mut over_res = valid_res;
    over_res.afterstate.next_pair_index = PAIR_CAPACITY_24 + 1;
    seeds.push(over_res.encode().to_vec());

    // u64::MAX index
    let mut max_res = valid_res;
    max_res.afterstate.next_pair_index = u64::MAX;
    seeds.push(max_res.encode().to_vec());

    // Non-canonical root limb (= P)
    let mut bad_root = valid_res.encode();
    let p_bytes = aspis_core::field::P.to_le_bytes();
    bad_root[48..52].copy_from_slice(&p_bytes);
    seeds.push(bad_root.to_vec());

    // Non-canonical last frontier limb
    let mut bad_front = valid_res.encode();
    let last_off = 48 + 40 * TREE_DEPTH_24 + 36;
    bad_front[last_off..last_off + 4].copy_from_slice(&p_bytes);
    seeds.push(bad_front.to_vec());

    // bad_ret_verifier stub output (888 bytes of 0xEE)
    seeds.push(vec![0xeeu8; TERMINAL_RESULT_24_BYTES]);
    // Empty, truncated, extended
    seeds.push(Vec::new());
    seeds.push(valid_res.encode()[..TERMINAL_RESULT_24_BYTES - 1].to_vec());
    let mut ext = valid_res.encode().to_vec();
    ext.push(0);
    seeds.push(ext);
    // All-zero 888 bytes
    seeds.push(vec![0u8; TERMINAL_RESULT_24_BYTES]);
    // Valid digest24 bytes encoded for lane checks
    seeds.push(encode_digest24_canonical(&after1.root).to_vec());

    (seeds, binding, live_seq)
}

fn main() {
    let cfg = FuzzConfig::from_args(10_000_000, 1800, 0xA524_5B60_0004_0004);
    let mut rng = Rng::from_seed(cfg.seed);
    let mut cov = Coverage::new(12);
    let (mut corpus, binding, live_seq) = build_seed_corpus();

    // Load any extra external corpus files.
    for (_name, bytes) in load_corpus(cfg.corpus_dir.as_deref()) {
        if bytes.len() <= 2048 {
            corpus.push(bytes);
        } else if bytes.len() >= TERMINAL_RESULT_24_BYTES {
            corpus.push(bytes[..TERMINAL_RESULT_24_BYTES].to_vec());
        }
    }

    let start = Instant::now();
    let mut execs: u64 = 0;
    let mut crashes: u64 = 0;
    let mut buf = Vec::with_capacity(1024);

    // First verify every seed directly.
    for seed in &corpus {
        let mut c_seed = cov.clone();
        let res = catch_unwind(AssertUnwindSafe(|| {
            check_retdata(seed, &binding, live_seq, &mut c_seed);
        }));
        cov = c_seed;
        if res.is_err() {
            crashes += 1;
            let _ = save_crash(&cfg.crash_dir, "retdata_seed_crash", seed);
        }
        execs += 1;
    }

    while execs < cfg.execs && start.elapsed().as_secs() < cfg.max_secs && crashes == 0 {
        let seed_idx = rng.usize(corpus.len());
        buf.clear();
        if rng.usize(20) == 0 {
            let len = match rng.usize(4) {
                0 => TERMINAL_RESULT_24_BYTES,
                1 => TREE_STATE_24_BYTES,
                2 => rng.usize(64),
                _ => rng.usize(1024),
            };
            buf.resize(len, 0);
            rng.fill_bytes(&mut buf);
        } else {
            buf.extend_from_slice(&corpus[seed_idx]);
            mutate_bytes(&mut rng, &mut buf, &corpus, 1024, 6);
        }

        // Occasionally inject targeted valid-magic / binding-match / boundary-index mutations
        if rng.usize(4) == 0 && buf.len() == TERMINAL_RESULT_24_BYTES {
            buf[0..8].copy_from_slice(MAGIC_RESULT_24);
            if rng.bool() {
                buf[8..40].copy_from_slice(&binding);
            }
            if rng.usize(2) == 0 {
                let idx = match rng.usize(5) {
                    0 => 0u64,
                    1 => live_seq + 1,
                    2 => PAIR_CAPACITY_24,
                    3 => PAIR_CAPACITY_24 + 1,
                    _ => u64::MAX,
                };
                buf[40..48].copy_from_slice(&idx.to_le_bytes());
            }
            // Occasionally flip a single M31 limb to P - 1 / P / P + 1 / u32::MAX
            if rng.bool() {
                let limb_idx = rng.usize(21 * 10);
                let off = 48 + limb_idx * 4;
                let v = match rng.usize(4) {
                    0 => aspis_core::field::P - 1,
                    1 => aspis_core::field::P,
                    2 => aspis_core::field::P + 1,
                    _ => u32::MAX,
                };
                buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
            }
            cov.mark(11);
        }

        let seq_probe = if (execs & 31) == 0 { u64::MAX } else { live_seq };
        let res = catch_unwind(AssertUnwindSafe(|| {
            check_retdata(&buf, &binding, seq_probe, &mut cov);
        }));
        if res.is_err() {
            crashes += 1;
            let min = minimize_bytes(buf.clone(), |cand| {
                let mut tmp = Coverage::new(64);
                catch_unwind(AssertUnwindSafe(|| {
                    check_retdata(cand, &binding, seq_probe, &mut tmp);
                }))
                .is_err()
            });
            let _ = save_crash(&cfg.crash_dir, &format!("retdata_crash_{crashes}"), &min);
            break;
        }
        execs += 1;
    }

    let elapsed = start.elapsed().as_secs_f64();
    let rate = if elapsed > 0.0 { execs as f64 / elapsed } else { 0.0 };
    let json = format!(
        "{{\n  \"target\": \"fuzz_retdata_w24\",\n  \"seed\": {},\n  \"execs\": {},\n  \"elapsed_secs\": {:.3},\n  \"execs_per_sec\": {:.1},\n  \"corpus_size\": {},\n  \"coverage_buckets_hit\": {},\n  \"coverage_buckets_total\": {},\n  \"crashes\": {}\n}}\n",
        cfg.seed,
        execs,
        elapsed,
        rate,
        corpus.len(),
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
