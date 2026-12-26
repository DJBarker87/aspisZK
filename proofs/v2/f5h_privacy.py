#!/usr/bin/env python3
"""Overlay H2 for hardened native quintic V2: base-column trace guard, inactive balancing,
Phase B rank types, and StateOnlyAttemptSecrets wiring (REVIEW-F5.md item 3a).

Modifies:
  - `crates/aspis-statement/src/pool_v1/f5w24_trace.rs`
    (adds `is_free_base_cell_24`, updates `apply_hiding_noise_24` to inactive-balance all
     27 base columns on dependent row 1023)
  - `crates/aspis-r1-cost-probe/src/f5w24_rank.rs`
    (replaces Phase A imports with Phase B `f5w24_format::COLS` / `PreparedF5W24` /
     `PairForestTerminalStatement24`, adds per-column M31 `trace_guard_w24` over all 27
     base columns, wires it into `check_proof_guard_f5`)
  - `crates/aspis-r1-cost-probe/src/f5w24_prover.rs`
    (wires `StateOnlyAttemptSecrets` + `InMemoryStateOnlyMaskNonceStore`, runs
     `trace_guard_w24` before publishing, asserts `inactive == F::ZERO`)

Applies cleanly on top of Phase B (`prepare_f5w24.sh`) + `f5h_settlement.py`.
"""
from pathlib import Path


def rep_once(s: str, old: str, new: str) -> str:
    if new in s:
        return s
    cnt = s.count(old)
    assert cnt == 1, f"expected 1 occurrence, got {cnt}: {old[:140]!r}"
    return s.replace(old, new, 1)


NEW_NOISE_FN = r'''/// Exact predicate identifying relation-free cells of the 27 base columns
/// (`state[0..24]` and `aux[0..3]`). Row 1023 is free in every column and is
/// copy-inactive, serving as the dependent balancing cell for `apply_hiding_noise_24`
/// and `trace_guard_w24`.
pub const fn is_free_base_cell_24(row: usize, col: usize) -> bool {
    if row >= TRACE_ROWS_24 || col >= BASE_COLS_24 {
        return false;
    }
    let blk = row >> 4;
    let loc = row & 15;
    if col < STATE_COLS_24 {
        if blk < 57 {
            loc >= 13
        } else if blk < 63 {
            match loc {
                1 | 5 | 9 | 13 => col >= 11,
                2 | 6 | 10 | 14 => col >= 20,
                _ => true,
            }
        } else {
            const B63_FREE: [usize; 16] = [
                11, 11, 11, 11, 11, 11, 19, 16, 11, 13, 12, 0, 11, 0, 11, 0,
            ];
            col >= B63_FREE[loc]
        }
    } else {
        !(blk < 57 && loc >= 2 && loc <= 5)
    }
}

/// Fill every relation-free cell of `state[0..24]` and `aux[0..3]` (`row < 1023`) with
/// uniform M31 noise, then inactive-balance each of the 27 base columns on the dependent
/// copy-inactive free cell `row = 1023` so its sum over all copy-inactive rows is zero.
/// Constrained cells are never touched.
pub fn apply_hiding_noise_24<F: Fn(&[&[u8]]) -> [u8; 32]>(
    trace: &mut Trace24,
    hash: F,
    seed: &[u8; 32],
) {
    let mut counter = 0u64;
    let mut next_m31 = || -> M31 {
        loop {
            let block = hash(&[b"UNPROVED:V2:F5W24:TRACE-NOISE", seed, &counter.to_le_bytes()]);
            counter += 1;
            for chunk in block.chunks_exact(4) {
                let w = u32::from_le_bytes(chunk.try_into().unwrap()) & 0x7fff_ffff;
                if w < P {
                    return M31(w);
                }
            }
        }
    };
    for col in 0..BASE_COLS_24 {
        for row in 0..(TRACE_ROWS_24 - 1) {
            if is_free_base_cell_24(row, col) {
                let v = next_m31();
                if col < STATE_COLS_24 {
                    trace.state[col][row] = v;
                } else {
                    trace.aux[col - STATE_COLS_24][row] = v;
                }
            }
        }
        // Inactive-balance base column `col` on row 1023 (free in all 27 cols, copy-inactive).
        let mut inactive_sum = M31::ZERO;
        for row in 0..(TRACE_ROWS_24 - 1) {
            if super::f5w24_copy::ACTIVE_ROW_MASKS_24[row >> 4] & (1u16 << (row & 15)) == 0 {
                let v = if col < STATE_COLS_24 {
                    trace.state[col][row]
                } else {
                    trace.aux[col - STATE_COLS_24][row]
                };
                inactive_sum = inactive_sum.add(v);
            }
        }
        let balance = M31::ZERO.sub(inactive_sum);
        if col < STATE_COLS_24 {
            trace.state[col][TRACE_ROWS_24 - 1] = balance;
        } else {
            trace.aux[col - STATE_COLS_24][TRACE_ROWS_24 - 1] = balance;
        }
        #[cfg(debug_assertions)]
        {
            let mut check = M31::ZERO;
            for row in 0..TRACE_ROWS_24 {
                if super::f5w24_copy::ACTIVE_ROW_MASKS_24[row >> 4] & (1u16 << (row & 15)) == 0 {
                    let v = if col < STATE_COLS_24 {
                        trace.state[col][row]
                    } else {
                        trace.aux[col - STATE_COLS_24][row]
                    };
                    check = check.add(v);
                }
            }
            debug_assert_eq!(check, M31::ZERO);
        }
    }
}
'''


TRACE_GUARD_FN = r'''
fn m31_insert_col(
    basis: &mut Vec<Vec<M31>>,
    used: &mut [bool],
    rank: &mut usize,
    col: &mut [M31],
) {
    let n = col.len();
    for p in 0..n {
        let factor = col[p];
        if factor == M31::ZERO {
            continue;
        }
        if used[p] {
            let pivot = &basis[p];
            for i in p..n {
                col[i] = col[i].sub(factor.mul(pivot[i]));
            }
        } else {
            let inv = factor.try_inv().unwrap();
            for i in p..n {
                col[i] = col[i].mul(inv);
            }
            basis[p].copy_from_slice(col);
            used[p] = true;
            *rank += 1;
            return;
        }
    }
}

fn m31_rank_subset(balanced: &[Vec<M31>], n_obs: usize, pred: impl Fn(usize) -> bool) -> usize {
    let mut basis = vec![vec![M31::ZERO; n_obs]; n_obs];
    let mut used = vec![false; n_obs];
    let mut rank = 0usize;
    let mut col = vec![M31::ZERO; n_obs];
    for row in 0..1023 {
        if rank == n_obs {
            break;
        }
        if pred(row) {
            col.copy_from_slice(&balanced[row]);
            m31_insert_col(&mut basis, &mut used, &mut rank, &mut col);
        }
    }
    rank
}

/// Per-column M31 trace rank guard for all 27 base columns (`state[0..24]`, `aux[0..3]`)
/// with dependent inactive-balancing cell at row 1023 (matching release `prover.rs:1675-1798`).
///
/// Covers all `4 * 5` row-25 M31 coordinates (`z, succ_z, xor12_z, mask_extra`),
/// `ood_count * 5` OOD M31 coordinates, and `17 * 4 = 68` query-fibre leaf M31 coordinates.
/// Passes iff for every base column `c in 0..27`, the balanced free cells `row < 1023`
/// span the full balanced observation space of all rows `0..1023`.
pub fn trace_guard_w24(
    w: &PointWeightsF5W24,
    queries: &[u32],
    ood_count: usize,
) -> Result<([usize; 27], usize), Error> {
    use aspis_core::r0::domain;
    use aspis_core::r0::fold::phi_inverse;
    use aspis_statement::pool_v1::f5w24_copy::ACTIVE_ROW_MASKS_24;
    use aspis_statement::pool_v1::f5w24_trace::is_free_base_cell_24;
    use crate::transport::Variant;

    assert_eq!(queries.len(), 17);
    let n_f_kinds = 4 + ood_count; // kinds 1..=(4 + ood_count)
    let q_base = 5 * n_f_kinds;
    let n_obs = q_base + 4 * queries.len();
    let mut raw = vec![vec![M31::ZERO; n_obs]; 1024];

    // 1. Row-25 claims (kinds 1..=4) and OOD endpoints (kinds 5..=4+ood_count): 5 M31 coords each
    for j in 0..1024 {
        let r = Variant::S2.row(j);
        for kind in 1..=n_f_kinds {
            let val = w.raw(kind, j);
            let off = 5 * (kind - 1);
            for limb in 0..5 {
                raw[r][off + limb] = M31(val.0[limb]);
            }
        }
    }

    // 2. Query fibre openings: 17 queries x 4 points, matching `open_fibre_f5` bit for bit
    for (qi, &u) in queries.iter().enumerate() {
        let fibre = FibreIndex::new(u as usize).map_err(|_| Error::Query)?;
        let pt = domain::fibre_point(fibre);
        let lbasis = basis_m31(line_node(fibre));
        let unit_cols: [[M31; 4]; 4] = core::array::from_fn(|k| {
            let mut e = [M31::ZERO; 4];
            e[k] = M31::ONE;
            phi_inverse(pt.x, pt.y, e)
        });
        let off = q_base + 4 * qi;
        for j in 0..256 {
            let bj = lbasis[j];
            for k in 0..4 {
                let r = Variant::S2.row(4 * j + k);
                for s in 0..4 {
                    raw[r][off + s] = bj.mul(unit_cols[k][s]);
                }
            }
        }
    }

    // 3. Apply dependent inactive balancing at row 1023 (`prover.rs:1723-1736`)
    let dep = raw[1023].clone();
    let mut balanced = vec![vec![M31::ZERO; n_obs]; 1023];
    for row in 0..1023 {
        let inactive = ACTIVE_ROW_MASKS_24[row >> 4] & (1u16 << (row & 15)) == 0;
        if inactive {
            for i in 0..n_obs {
                balanced[row][i] = raw[row][i].sub(dep[i]);
            }
        } else {
            balanced[row].copy_from_slice(&raw[row]);
        }
    }

    // 4. Verify per-column M31 coverage over all 27 base columns (`prover.rs:1757-1773`)
    let mut full = n_obs;
    let mut full_computed = false;
    let mut col_ranks = [0usize; 27];
    for col in 0..27 {
        let rank = m31_rank_subset(&balanced, n_obs, |r| is_free_base_cell_24(r, col));
        col_ranks[col] = rank;
        if rank < n_obs {
            if !full_computed {
                full = m31_rank_subset(&balanced, n_obs, |_| true);
                full_computed = true;
            }
            if rank != full {
                return Err(Error::Rejected);
            }
        }
    }
    Ok((col_ranks, full))
}
'''


def main() -> None:
    # 1. Patch f5w24_trace.rs
    trace_path = Path("crates/aspis-statement/src/pool_v1/f5w24_trace.rs")
    ts = trace_path.read_text()
    marker = "/// Fill every relation-free cell of `state[0..24]` and `aux[0..3]` with uniform M31 noise."
    if "pub const fn is_free_base_cell_24" not in ts:
        idx = ts.index(marker)
        ts = ts[:idx] + NEW_NOISE_FN
        trace_path.write_text(ts)

    # 2. Patch f5w24_rank.rs
    rank_path = Path("crates/aspis-r1-cost-probe/src/f5w24_rank.rs")
    rk = rank_path.read_text()
    rk = rep_once(
        rk,
        "use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;\n"
        "use crate::f5_format::COLS;\n"
        "use crate::f5_verify::PreparedF5;",
        "use aspis_core::r0::CodeField;\n"
        "use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;\n"
        "use crate::f5w24_format::COLS;\n"
        "use crate::f5w24_verify::PreparedF5W24;",
    )
    rk = rep_once(
        rk,
        "pub fn check_proof_guard_f5<H: Digest32>(\n"
        "    public: Public<'_>,\n"
        "    proof: &[u8],\n"
        "    hash: H,\n"
        ") -> Result<[usize; 3], Error> {\n"
        "    let mut g = [F::ZERO; COLS];\n"
        "    let p = PreparedF5::from_proof(public, proof, hash, &mut g)?;\n"
        "    let w = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;\n"
        "    let r = ranks_joint_f5(&w, &w.materialize(p.kappa), p.gamma, p.alpha, &p.queries);\n"
        "    if hiding_rank_f5(r) {\n"
        "        Ok(r)\n"
        "    } else {\n"
        "        Err(Error::Rejected)\n"
        "    }\n"
        "}",
        TRACE_GUARD_FN
        + "\npub fn check_proof_guard_f5<H: Digest32>(\n"
        "    public: &PairForestTerminalStatement24,\n"
        "    proof: &[u8],\n"
        "    hash: H,\n"
        ") -> Result<([usize; 3], [usize; 27]), Error> {\n"
        "    let mut g = [F::ZERO; COLS];\n"
        "    let p = PreparedF5W24::from_proof(public, proof, hash, &mut g)?;\n"
        "    let w = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;\n"
        "    let r = ranks_joint_f5(&w, &w.materialize(p.kappa), p.gamma, p.alpha, &p.queries);\n"
        "    if !hiding_rank_f5(r) {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    let (base_ranks, _) = trace_guard_w24(&w, &p.queries, p.z.len())?;\n"
        "    Ok((r, base_ranks))\n"
        "}",
    )
    rank_path.write_text(rk)

    # 3. Patch f5w24_prover.rs
    pr_path = Path("crates/aspis-r1-cost-probe/src/f5w24_prover.rs")
    pr = pr_path.read_text()
    pr = rep_once(
        pr,
        "use aspis_prover::state_only_entropy::StateOnlyAttemptSecrets;",
        "use aspis_prover::state_only_entropy::StateOnlyAttemptSecrets;\n"
        "use aspis_prover::state_only_hiding::InMemoryStateOnlyMaskNonceStore;",
    )
    pr = rep_once(
        pr,
        "use crate::f5w24_rank::{fold_f5, hiding_rank_f5, ranks_joint_f5, selected};",
        "use crate::f5w24_rank::{fold_f5, hiding_rank_f5, ranks_joint_f5, selected, trace_guard_w24};",
    )
    pr = rep_once(
        pr,
        "    let _ = (&binding, &attempt);\n"
        "    let mask_nonce = context.mask_nonce;\n"
        "    let mut noised = trace.clone();\n"
        "    apply_hiding_noise_24(&mut noised, raw_hash, &mask_nonce);\n"
        "    let masks = ACTIVE_ROW_MASKS_24;\n"
        "\n"
        "    let d_rows = derive_balanced_d(hash, &mask_nonce, &ctx_bytes, &masks);\n"
        "    let h_pad_rows = derive_balanced_h_padding(hash, &mask_nonce, &ctx_bytes, &masks);\n"
        "\n"
        "    let base_rows: [[M31; 1024]; 27] = core::array::from_fn(|i| noised.base_column_array(i));\n"
        "    let base_coeffs: [[M31; 1024]; 27] =\n"
        "        core::array::from_fn(|i| Variant::S2.coefficients(&base_rows[i]));\n"
        "    let d_coeffs = Variant::S2.coefficients(&d_rows);\n"
        "\n"
        "    let c1_salts = derive_salts(hash, &mask_nonce, &ctx_bytes, merkle::C1_TAG);\n"
        "    let c2_salts = derive_salts(hash, &mask_nonce, &ctx_bytes, merkle::C2_TAG);\n"
        "    let folded_salts = derive_salts(hash, &mask_nonce, &ctx_bytes, 0x72);",
        "    // Reserve attempt nonce durably and derive private seeds from StateOnlyAttemptSecrets.\n"
        "    let mut nonce_store = InMemoryStateOnlyMaskNonceStore::default();\n"
        "    let (reserved, _legacy_material) = attempt\n"
        "        .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(\n"
        "            hash,\n"
        "            binding,\n"
        "            context,\n"
        "            &mut nonce_store,\n"
        "        )\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let private_trace_seed = reserved\n"
        "        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7e, 0)\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let private_col_seed = reserved\n"
        "        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7f, 0)\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let mut noised = trace.clone();\n"
        "    apply_hiding_noise_24(&mut noised, raw_hash, &private_trace_seed);\n"
        "    let masks = ACTIVE_ROW_MASKS_24;\n"
        "\n"
        "    let d_rows = derive_balanced_d(hash, &private_col_seed, &ctx_bytes, &masks);\n"
        "    let h_pad_rows = derive_balanced_h_padding(hash, &private_col_seed, &ctx_bytes, &masks);\n"
        "\n"
        "    let base_rows: [[M31; 1024]; 27] = core::array::from_fn(|i| noised.base_column_array(i));\n"
        "    let base_coeffs: [[M31; 1024]; 27] =\n"
        "        core::array::from_fn(|i| Variant::S2.coefficients(&base_rows[i]));\n"
        "    let d_coeffs = Variant::S2.coefficients(&d_rows);\n"
        "\n"
        "    let salt_seed = reserved\n"
        "        .derive_pool_v1_leaf_salt_with_digest(hash, context, 0x7d, 0)\n"
        "        .map_err(|_| Error::Semantic)?;\n"
        "    let c1_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C1_TAG);\n"
        "    let c2_salts = derive_salts(hash, &salt_seed, &ctx_bytes, merkle::C2_TAG);\n"
        "    let folded_salts = derive_salts(hash, &salt_seed, &ctx_bytes, 0x72);",
    )
    pr = rep_once(
        pr,
        "    let inactive_bytes = inactive.to_le_bytes();",
        "    debug_assert_eq!(inactive, F::ZERO, \"all 27 base columns, H, and D must be inactive-balanced\");\n"
        "    let inactive_bytes = inactive.to_le_bytes();",
    )
    pr = rep_once(
        pr,
        "    // Active F-linear rank guard before publishing!\n"
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);\n"
        "    if !hiding_rank_f5(rank_triple) {\n"
        "        return Err(Error::Rejected);\n"
        "    }",
        "    // Active F-linear rank guard on (H, D) AND per-column M31 trace_guard on all 27 base columns!\n"
        "    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);\n"
        "    if !hiding_rank_f5(rank_triple) {\n"
        "        return Err(Error::Rejected);\n"
        "    }\n"
        "    let _base_trace_ranks = trace_guard_w24(&w, &queries, 2)?;",
    )
    pr_path.write_text(pr)

    print("Applied f5h_privacy.py cleanly.")


if __name__ == "__main__":
    main()
