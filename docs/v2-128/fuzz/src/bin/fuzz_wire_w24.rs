//! Mutation and structure-aware fuzzer for the Aspis V2 width-24 proof wire
//! format and the verifier's 41-frame sequential reader (`docs/v2-128/lean/P9/Wire.lean`).
//!
//! Covers:
//!   - `parse_shape_f5` (exact 65,372-byte length, magic `ASPIS5BG`, variant tag 2, 7 zero bytes)
//!   - `canonical_scan_f5` (OOD, inactive, round0, round1, final_message, 21 opening leaves)
//!   - `row_shape_f5` and `parse_record_f5` across rows `0..=27` and out-of-range rows
//!   - `decode_f_slice` and `wide_round_f5`
//!   - Independent 41-frame reader mirror of `P9/Wire.lean` (`0..=27`, `30..=35`, `49..=55`)
//!   - `checked_geometry_f5` (all 21 geometry hints and 5 inverse checks)
//!   - `read_state_f5` and `PreparedF5W24::from_proof` (with SHA-256)
//!   - `verify_unobserved` (full verifier entry point on a bounded cadence)

use aspis_core::digest::Digest32;
use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::P;
use aspis_r1_cost_probe::f5w24_format::{
    canonical_scan_f5, parse_record_f5, parse_shape_f5, row_shape_f5, COLS, F_BYTES,
    GEOMETRY_BYTES, MAGIC, OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY,
    OFF_NODES, OFF_OOD, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1, OFF_SEMANTIC, OPENING_BYTES,
    PROOF_BYTES, QUERIES, SEMANTIC_PREFIX_BYTES,
};
use aspis_r1_cost_probe::f5w24_one_tx::{checked_geometry_f5, verify_unobserved};
use aspis_r1_cost_probe::f5w24_verify::{
    decode_f_slice, read_state_f5, wide_round_f5, PreparedF5W24,
};
use aspis_statement::pool_v1::f5w24_types::{
    PairForestTerminalStatement24, PairLatePublicStatement24, PairLiveSnapshot24,
    PairVerifiedAfterstate24, PaymentPublic24, WithdrawalPublic24,
};
use aspis_statement::poseidon24::PAIR_EMPTY_ROOTS_24;
use aspis_v2_fuzz::rng::{load_corpus, minimize_bytes, mutate_bytes, save_crash, Coverage, FuzzConfig, Rng};
use sha2::{Digest as _, Sha256};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::time::Instant;

#[derive(Clone, Copy)]
struct HostSha256;

impl Digest32 for HostSha256 {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for part in parts {
            h.update(part);
        }
        h.finalize().into()
    }

    fn digest_into(&self, parts: &[&[u8]], out: &mut [u8; 32]) {
        *out = self.digest(parts);
    }
}

/// Mirror of `P9/Wire.lean:recordOffset`.
const fn lean_record_offset(r: usize) -> usize {
    let d1 = if r > 4 { 32 } else { 0 };
    let d2 = if r > 16 { 20 } else { 0 };
    let d3 = if r > 17 { 540 * (r - 17) } else { 0 };
    48 + 5 * r + d1 + d2 + d3
}

/// Check that every 4-byte little-endian word in `slice` is canonical `< P`.
#[inline(always)]
fn words_canonical_ref(slice: &[u8]) -> bool {
    if slice.len() % 4 != 0 {
        return false;
    }
    for w in slice.chunks_exact(4) {
        let v = u32::from_le_bytes([w[0], w[1], w[2], w[3]]);
        if v >= P {
            return false;
        }
    }
    true
}

/// Independent check of all 41 frames in `P9/Wire.lean` (`rows = 0..27 ++ 30..35 ++ 49..55`)
/// against Rust's `parse_shape_f5`, `parse_record_f5`, and `canonical_scan_f5`.
fn check_41_frames(proof: &[u8], cov: &mut Coverage) {
    // 1. Header check agreement
    let rust_shape = parse_shape_f5(proof);
    let ref_shape = proof.len() == PROOF_BYTES
        && &proof[..8] == MAGIC
        && proof[8] == 2
        && proof[9..16] == [0u8; 7];
    assert_eq!(rust_shape.is_ok(), ref_shape, "parse_shape_f5 disagrees with P9/Wire.lean");
    if !ref_shape {
        cov.mark(0);
        return;
    }
    cov.mark(1);

    // 2. Semantic rows 0..=27 (first 28 of the 41 frames)
    let mut sem_all_ok = true;
    for row in 0..=27u8 {
        let r = row as usize;
        let off = lean_record_offset(r);
        let (tag, size) = row_shape_f5(row).expect("missing row shape 0..=27");
        let rec = &proof[off..off + 5 + size];
        let parsed = parse_record_f5(row, rec);
        let ref_ok = rec[0] == tag && rec[1..5] == (size as u32).to_le_bytes();
        assert_eq!(parsed.is_ok(), ref_ok, "parse_record_f5 disagrees on row {row}");
        if ref_ok {
            if row == 16 {
                let f_ok = F::from_le_bytes(&rec[5..]).is_some();
                if f_ok {
                    cov.mark(2);
                } else {
                    sem_all_ok = false;
                    cov.mark(3);
                }
            } else if row >= 17 && row <= 26 {
                let d_ok = decode_f_slice(&rec[5..], size / F_BYTES).is_ok();
                assert_eq!(d_ok, words_canonical_ref(&rec[5..]), "decode_f_slice canonicality mismatch");
                if d_ok {
                    cov.mark(4);
                } else {
                    sem_all_ok = false;
                    cov.mark(5);
                }
            } else if row == 27 {
                let d_ok = decode_f_slice(&rec[5..], 4 * COLS).is_ok();
                assert_eq!(d_ok, words_canonical_ref(&rec[5..]), "row 27 canonicality mismatch");
                if d_ok {
                    cov.mark(6);
                } else {
                    sem_all_ok = false;
                    cov.mark(7);
                }
            }
        } else {
            sem_all_ok = false;
            cov.mark(8);
        }
    }

    // 3. Remaining frame regions: 30..=35 (6 frames) and 49..=55 (7 frames -> 28+6+7 = 41)
    let rust_scan = canonical_scan_f5(proof);
    let mut ref_scan = words_canonical_ref(&proof[OFF_OOD..OFF_FOLDED_ROOT])
        && words_canonical_ref(&proof[OFF_ROUND1..OFF_OPENINGS]);
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        ref_scan &= words_canonical_ref(&q[..672]) && words_canonical_ref(&q[736..896]);
    }
    assert_eq!(rust_scan.is_ok(), ref_scan, "canonical_scan_f5 disagrees with reference word scan");
    if rust_scan.is_ok() {
        cov.mark(9);
    } else {
        cov.mark(10);
    }

    // Frame 50..=55 certificate words (6 * 80 bytes = 480 bytes at OFF_CERTIFICATE)
    for k in 0..6usize {
        let start = OFF_CERTIFICATE + k * 80;
        if words_canonical_ref(&proof[start..start + 80]) {
            cov.mark(11 + k);
        } else {
            cov.mark(17 + k);
        }
    }

    // Record shape check for valid-semantic full proof
    if sem_all_ok && ref_scan {
        cov.mark(23);
    }

    // Row 27 + round17 sanity: confirm lean_record_offset(27) + 5 + 2400 == OFF_OOD
    debug_assert_eq!(lean_record_offset(27) + 5 + 2400, OFF_OOD);
    debug_assert_eq!(OFF_CERTIFICATE + 6 * 80, OFF_GEOMETRY);
    debug_assert_eq!(OFF_GEOMETRY + GEOMETRY_BYTES, PROOF_BYTES);
    debug_assert_eq!(OFF_ROUND0 + 240, OFF_FOLDED_ROOT);
    debug_assert_eq!(OFF_FOLDED_ROOT + 32 + 240, OFF_FINAL);
    debug_assert_eq!(OFF_FINAL + 2560, OFF_OPENINGS);
}

fn dummy_statement() -> PairForestTerminalStatement24 {
    PairForestTerminalStatement24 {
        payment: PaymentPublic24::Withdrawal(WithdrawalPublic24 {
            pool: [0x33; 32],
            deployment_domain: [0x44; 32],
            anchor_sequence: 0,
            asset_id: aspis_core::field::M31(1),
            anchor_root: PAIR_EMPTY_ROOTS_24[20],
            nullifier: PAIR_EMPTY_ROOTS_24[1],
            amount: 1_000_000,
            destination_token_account: [0x55; 32],
            change_commitment: PAIR_EMPTY_ROOTS_24[2],
            fee_amount: 37,
            fee_payout_token_account: [0x66; 32],
            delivery_digest: [0x77; 32],
        }),
        transition: PairLatePublicStatement24 {
            live_snapshot: PairLiveSnapshot24 {
                pool: [0x33; 32],
                deployment_domain: [0x44; 32],
                sequence: 0,
                next_pair_index: 0,
                current_root: PAIR_EMPTY_ROOTS_24[20],
                frontier: core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]),
            },
            candidate_afterstate: PairVerifiedAfterstate24 {
                next_pair_index: 1,
                next_root: PAIR_EMPTY_ROOTS_24[19],
                next_frontier: core::array::from_fn(|l| PAIR_EMPTY_ROOTS_24[l]),
            },
            output_lane: 0,
            checkpoint_sequence: 0,
        },
    }
}

fn main() {
    let cfg = FuzzConfig::from_args(10_000_000, 1800, 0xA515_5B60_0002_0002);
    let mut rng = Rng::from_seed(cfg.seed);
    let mut cov = Coverage::new(39);
    let stmt = dummy_statement();

    let mut corpus: Vec<Vec<u8>> = load_corpus(cfg.corpus_dir.as_deref())
        .into_iter()
        .map(|(_n, b)| b)
        .collect();
    if corpus.is_empty() {
        // Fallback minimal structurally-headed buffer so harness still runs without external dir.
        let mut fallback = vec![0u8; PROOF_BYTES];
        fallback[..8].copy_from_slice(MAGIC);
        fallback[8] = 2;
        corpus.push(fallback);
    }

    // Confirm every seeded V2 fixture satisfies parse_shape_f5, canonical_scan_f5, and all 28 record headers.
    let mut valid_shape_seeds = 0usize;
    let mut valid_canon_seeds = 0usize;
    for seed in &corpus {
        if parse_shape_f5(seed).is_ok() {
            valid_shape_seeds += 1;
            if canonical_scan_f5(seed).is_ok() {
                valid_canon_seeds += 1;
            }
        }
    }

    let start = Instant::now();
    let mut execs: u64 = 0;
    let mut sha_transcript_execs: u64 = 0;
    let mut full_verify_execs: u64 = 0;
    let mut crashes: u64 = 0;
    let mut buf = Vec::with_capacity(PROOF_BYTES + 64);
    let mut queries = [0u32; QUERIES];

    // Verify all raw seeds through every entry point first.
    for seed in &corpus {
        let mut c_seed = cov.clone();
        let res = catch_unwind(AssertUnwindSafe(|| {
            check_41_frames(seed, &mut c_seed);
            if seed.len() >= OFF_GEOMETRY + GEOMETRY_BYTES {
                for i in 0..QUERIES {
                    queries[i] = (i as u32) * 97;
                }
                let _ = checked_geometry_f5(&queries, &seed[OFF_GEOMETRY..OFF_GEOMETRY + GEOMETRY_BYTES]);
            }
            if seed.len() >= OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES {
                let _ = read_state_f5(&stmt, &seed[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES], HostSha256);
                let mut g = [aspis_core::field::Decic::ZERO; COLS];
                let _ = PreparedF5W24::from_proof(&stmt, seed, HostSha256, &mut g);
                let _ = verify_unobserved(&stmt, seed, HostSha256);
            }
        }));
        cov = c_seed;
        if res.is_err() {
            crashes += 1;
            let _ = save_crash(&cfg.crash_dir, "wire_seed_crash", seed);
        }
        execs += 1;
        sha_transcript_execs += 1;
        full_verify_execs += 1;
    }

    while execs < cfg.execs && start.elapsed().as_secs() < cfg.max_secs && crashes == 0 {
        let seed_idx = rng.usize(corpus.len());
        buf.clear();

        let mode = rng.usize(16);
        if mode == 0 {
            // Length / header fuzzing (truncation, extension, arbitrary short blobs)
            let len = match rng.usize(5) {
                0 => 0,
                1 => rng.usize(64),
                2 => PROOF_BYTES - 1,
                3 => PROOF_BYTES + 1,
                _ => PROOF_BYTES,
            };
            buf.resize(len, 0);
            if len == PROOF_BYTES {
                buf.copy_from_slice(&corpus[seed_idx][..PROOF_BYTES.min(corpus[seed_idx].len())]);
                let p = rng.usize(16);
                buf[p] ^= 1u8 << rng.usize(8);
            } else {
                rng.fill_bytes(&mut buf);
            }
            cov.mark(30);
        } else {
            buf.extend_from_slice(&corpus[seed_idx]);
            // Structure-aware targeted mutations keep the header valid most of the time so deep checks run.
            let ops = 1 + rng.usize(4);
            for _ in 0..ops {
                if buf.len() == PROOF_BYTES {
                    match rng.usize(8) {
                        0 => {
                            // Mutate semantic record header/payload
                            let row = rng.usize(28);
                            let off = lean_record_offset(row);
                            let size = row_shape_f5(row as u8).unwrap().1;
                            let pos = off + rng.usize(5 + size);
                            if rng.bool() && pos + 4 <= off + 5 + size {
                                let v = rng.interesting_u32();
                                buf[pos..pos + 4].copy_from_slice(&v.to_le_bytes());
                            } else {
                                buf[pos] ^= 1u8 << rng.usize(8);
                            }
                            cov.mark(31);
                        }
                        1 => {
                            // Mutate OOD / inactive / round0 / folded_root / round1 / final
                            let pos = OFF_OOD + rng.usize(OFF_OPENINGS - OFF_OOD);
                            if pos + 4 <= OFF_OPENINGS && rng.bool() {
                                let v = rng.interesting_u32();
                                buf[pos..pos + 4].copy_from_slice(&v.to_le_bytes());
                            } else {
                                buf[pos] ^= 1u8 << rng.usize(8);
                            }
                            cov.mark(32);
                        }
                        2 => {
                            // Mutate one of the 21 opening leaves
                            let q = rng.usize(QUERIES);
                            let pos = OFF_OPENINGS + q * OPENING_BYTES + rng.usize(OPENING_BYTES);
                            if pos + 4 <= OFF_NODES && rng.bool() {
                                let v = rng.interesting_u32();
                                buf[pos..pos + 4].copy_from_slice(&v.to_le_bytes());
                            } else {
                                buf[pos] ^= 1u8 << rng.usize(8);
                            }
                            cov.mark(33);
                        }
                        3 => {
                            // Mutate Merkle nodes, certificate (rows 50..=55), or geometry hints
                            let pos = OFF_NODES + rng.usize(PROOF_BYTES - OFF_NODES);
                            buf[pos] ^= 1u8 << rng.usize(8);
                            cov.mark(34);
                        }
                        4 => {
                            // Write exact M31 modulus P at a word-aligned offset inside a checked region
                            let pos = OFF_OOD + rng.usize((OFF_OPENINGS - OFF_OOD) / 4) * 4;
                            buf[pos..pos + 4].copy_from_slice(&P.to_le_bytes());
                            cov.mark(35);
                        }
                        _ => {
                            let pos = rng.usize(buf.len());
                            buf[pos] = buf[pos].wrapping_add((1 + rng.usize(15)) as u8);
                        }
                    }
                } else {
                    mutate_bytes(&mut rng, &mut buf, &corpus, PROOF_BYTES + 32, 4);
                }
            }
        }

        let do_row_api = (execs & 3) == 0;
        let do_sha = (execs & 0x3ff) == 0;
        let do_full = (execs & 0x1fff) == 0;

        let res = catch_unwind(AssertUnwindSafe(|| {
            check_41_frames(&buf, &mut cov);

            if do_row_api {
                // Out-of-range row shapes and arbitrary slice lengths for parse_record_f5 / wide_round_f5
                let bad_row = (28 + (execs as usize % 228)) as u8;
                assert!(row_shape_f5(bad_row).is_none());
                assert!(parse_record_f5(bad_row, &buf[..buf.len().min(64)]).is_err());

                if buf.len() >= OFF_SEMANTIC + lean_record_offset(17) + 5 + 27 * F_BYTES {
                    let r17_off = lean_record_offset(17) + 5;
                    let payload = &buf[r17_off..r17_off + 27 * F_BYTES];
                    let _ = wide_round_f5(payload, F::ONE, F::from_m31(aspis_core::field::M31(7)));
                }
                let slice_end = (execs as usize) % (buf.len().min(128) + 1);
                let _ = decode_f_slice(&buf[..slice_end], slice_end / F_BYTES);

                if buf.len() >= OFF_GEOMETRY + GEOMETRY_BYTES {
                    for i in 0..QUERIES {
                        queries[i] = rng.next_u32() % (1u32 << 22);
                    }
                    let _ = checked_geometry_f5(&queries, &buf[OFF_GEOMETRY..OFF_GEOMETRY + GEOMETRY_BYTES]);
                    cov.mark(36);
                }
            }

            if do_sha && buf.len() >= OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES {
                let _ = read_state_f5(
                    &stmt,
                    &buf[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES],
                    HostSha256,
                );
                let mut g = [aspis_core::field::Decic::ZERO; COLS];
                let _ = PreparedF5W24::from_proof(&stmt, &buf, HostSha256, &mut g);
                sha_transcript_execs += 1;
                cov.mark(37);
            }

            if do_full {
                let _ = verify_unobserved(&stmt, &buf, HostSha256);
                full_verify_execs += 1;
                cov.mark(38);
            }
        }));

        if res.is_err() {
            crashes += 1;
            let min = minimize_bytes(buf.clone(), |cand| {
                let mut tmp = Coverage::new(64);
                catch_unwind(AssertUnwindSafe(|| {
                    check_41_frames(cand, &mut tmp);
                    if cand.len() >= OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES {
                        let _ = verify_unobserved(&stmt, cand, HostSha256);
                    }
                }))
                .is_err()
            });
            let _ = save_crash(&cfg.crash_dir, &format!("wire_crash_{crashes}"), &min);
            break;
        }
        execs += 1;
    }

    let elapsed = start.elapsed().as_secs_f64();
    let rate = if elapsed > 0.0 { execs as f64 / elapsed } else { 0.0 };
    let json = format!(
        "{{\n  \"target\": \"fuzz_wire_w24\",\n  \"seed\": {},\n  \"execs\": {},\n  \"sha_transcript_execs\": {},\n  \"full_verify_execs\": {},\n  \"elapsed_secs\": {:.3},\n  \"execs_per_sec\": {:.1},\n  \"corpus_size\": {},\n  \"valid_shape_seeds\": {},\n  \"valid_canon_seeds\": {},\n  \"coverage_buckets_hit\": {},\n  \"coverage_buckets_total\": {},\n  \"crashes\": {}\n}}\n",
        cfg.seed,
        execs,
        sha_transcript_execs,
        full_verify_execs,
        elapsed,
        rate,
        corpus.len(),
        valid_shape_seeds,
        valid_canon_seeds,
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
