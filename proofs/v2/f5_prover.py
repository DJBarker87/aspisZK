#!/usr/bin/env python3
"""Overlay 4 for native quintic F = M31[X]/(X^5 - X - 6): F-linear rank guard, native-F prover, stage harness wiring.

Adds `f5_rank.rs` and `f5_prover.rs` to `crates/aspis-r1-cost-probe/src/`, exports them
under `#[cfg(feature = "prover")]` from `lib.rs`, and wires `stage/.../relayer_stage2.rs`
(if present in the workspace) to `f5_prover` and `f5_one_tx`.
"""
from pathlib import Path

F5_RANK_RS = r'''//! Fixed-challenge F-linear rank probe and prover guard for native quintic F masking.
//!
//! Verifies:
//! 1. Unconditional round-and-terminal F-rank of the 280-entry single-column F mask D:
//!    rank_F(R) = 271, rank_F(T_mask) = 1, rank_F([R; T_mask]) = 271 (conditioned dim 270).
//! 2. Joint (H, D) opening-map F-rank (296 x 2048 over F):
//!    r[1] == r[0] + 1 && r[2] == r[1] (mask freedom 279, conditioned round dim 270,
//!    and full compensation of all 214 active copy rows of H by spare entries).
//! 3. Single-column O_D and O_H opening-map F-ranks (221 x 1024 over F).

use alloc::{vec, vec::Vec};
use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::M31;
use aspis_core::r0::domain::FibreIndex;
use aspis_core::Digest32;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::f5_format::COLS;
use crate::f5_verify::PreparedF5;
use crate::f5_weights::{powers_f, PointWeightsF5};
use crate::fast_domain::line_node;
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub fn selected(j: usize) -> bool {
    ((64..320).contains(&j) || j >= 960) && j % 16 < 14
}

pub fn hiding_rank_f5(r: [usize; 3]) -> bool {
    r[1] == r[0] + 1 && r[2] == r[1]
}

fn basis_m31(mut x: M31) -> Vec<M31> {
    let mut v = vec![M31::ONE];
    for _ in 0..8 {
        for j in 0..v.len() {
            v.push(v[j].mul(x));
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    v
}

pub fn fold_f5(q: &[F], alpha: F, dual: bool) -> Vec<F> {
    let count = q.len() / 4;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let at = 4 * i;
        let val = if dual {
            q[at]
                .add(alpha.mul(q[at + 3].add(alpha.mul(q[at + 2].add(alpha.mul(q[at + 1]))))))
                .mul_m31(QUARTER)
        } else {
            q[at].add(alpha.mul(q[at + 1].add(alpha.mul(q[at + 2].add(alpha.mul(q[at + 3]))))))
        };
        out.push(val);
    }
    out
}

fn eliminate_groups_f5(mut m: Vec<Vec<F>>, classes: &[u8], num_groups: usize) -> Vec<usize> {
    let cols = classes.len();
    let mut rank = 0usize;
    let mut out = vec![0usize; num_groups];
    let mut nonzero_cols = Vec::with_capacity(cols);
    for group in 0..num_groups {
        for j in 0..cols {
            if classes[j] as usize != group {
                continue;
            }
            let Some(i) = (rank..m.len()).find(|&i| m[i][j] != F::ZERO) else {
                continue;
            };
            m.swap(i, rank);
            let (top, rest) = m.split_at_mut(rank + 1);
            let p = &mut top[rank];
            let inv = p[j].try_inv().unwrap();
            nonzero_cols.clear();
            for k in 0..cols {
                if p[k] != F::ZERO {
                    p[k] = p[k].mul(inv);
                    nonzero_cols.push(k);
                }
            }
            for row in rest {
                let x = row[j];
                if x == F::ZERO {
                    continue;
                }
                for &k in &nonzero_cols {
                    row[k] = row[k].sub(x.mul(p[k]));
                }
            }
            rank += 1;
        }
        out[group] = rank;
    }
    out
}

fn dense_rank_f5(m: Vec<Vec<F>>) -> usize {
    let cols = m[0].len();
    let classes = vec![0u8; cols];
    eliminate_groups_f5(m, &classes, 1)[0]
}

fn individual_hd(m: &mut Vec<Vec<F>>, row: &[F]) {
    let mut h = vec![F::ZERO; 2048];
    h[0..1024].copy_from_slice(row);
    m.push(h);
    let mut d = vec![F::ZERO; 2048];
    d[1024..2048].copy_from_slice(row);
    m.push(d);
}

fn batched_hd(m: &mut Vec<Vec<F>>, row: &[F], gamma: F) {
    let mut v = Vec::with_capacity(2048);
    v.extend_from_slice(row);
    for &x in row {
        v.push(x.mul(gamma));
    }
    m.push(v);
}

fn build_single_rows_f5(
    w: &PointWeightsF5,
    weights: &[F],
    alpha: [F; 2],
    queries: &[u32],
) -> (Vec<Vec<F>>, Vec<Vec<F>>) {
    assert_eq!(queries.len(), 17);
    let a = powers_f::<4>(alpha[0]);
    let b = powers_f::<4>(alpha[1]);
    let mut indiv = Vec::with_capacity(7 + 68);
    let mut batch = Vec::with_capacity(64 + 68 + 14);
    for k in 0..7 {
        indiv.push((0..1024).map(|j| w.raw(k, j)).collect());
    }
    for block in 0..64 {
        let mut row = vec![F::ZERO; 1024];
        for s in 0..16 {
            row[16 * block + s] = a[s % 4].mul(b[s / 4]);
        }
        batch.push(row);
    }
    for &u in queries {
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            let mut row = vec![F::ZERO; 1024];
            for j in 0..256 {
                row[4 * j + s] = F::from_m31(base[j]);
            }
            indiv.push(row);
            let mut row = vec![F::ZERO; 1024];
            for j in 0..64 {
                for t in 0..4 {
                    row[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            batch.push(row);
        }
    }
    let next = fold_f5(weights, alpha[0], true);
    for r in 0..7 {
        let mut first = vec![F::ZERO; 1024];
        let mut second = vec![F::ZERO; 1024];
        for j in 0..1024 {
            for t in 0..4 {
                if j % 4 + PERM[t] == r {
                    first[j] = weights[j / 4 * 4 + t];
                }
                if j / 4 % 4 + PERM[t] == r {
                    second[j] = a[j % 4].mul(next[j / 16 * 4 + t]);
                }
            }
        }
        batch.push(first);
        batch.push(second);
    }
    (indiv, batch)
}

/// Joint (H, D) F-linear opening-map rank on spare S (1,554), selected D mask H_sel (280),
/// and active H copy rows C_H (214). Guard passes iff r[1] == r[0] + 1 && r[2] == r[1].
pub fn ranks_joint_f5(
    w: &PointWeightsF5,
    weights: &[F],
    gamma: F,
    alpha: [F; 2],
    queries: &[u32],
) -> [usize; 3] {
    let active = |j: usize| w.raw(0, j) == F::ZERO;
    assert_eq!((0..1024).filter(|&j| active(j)).count(), 214);
    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 280);
    assert!((0..1024).all(|j| !selected(j) || !active(j)));

    let (indiv, batch) = build_single_rows_f5(w, weights, alpha, queries);
    let mut m = Vec::with_capacity(2 * indiv.len() + batch.len());
    for row in &indiv {
        individual_hd(&mut m, row);
    }
    for row in &batch {
        batched_hd(&mut m, row, gamma);
    }
    assert_eq!(m.len(), 296);

    let classes: Vec<u8> = (0..2048)
        .map(|j| {
            if j < 1024 {
                if active(j) { 2 } else { 0 }
            } else if selected(j - 1024) {
                1
            } else {
                0
            }
        })
        .collect();
    let res = eliminate_groups_f5(m, &classes, 3);
    [res[0], res[1], res[2]]
}

/// Separate single-column F-linear opening-map ranks for D (221 x 1024) and H (221 x 1024).
pub fn ranks_single_f5(
    w: &PointWeightsF5,
    weights: &[F],
    alpha: [F; 2],
    queries: &[u32],
) -> ([usize; 2], [usize; 2]) {
    let active = |j: usize| w.raw(0, j) == F::ZERO;
    let (indiv, batch) = build_single_rows_f5(w, weights, alpha, queries);
    let mut rows = Vec::with_capacity(indiv.len() + batch.len());
    rows.extend(indiv);
    rows.extend(batch);
    assert_eq!(rows.len(), 221);

    let cls_d: Vec<u8> = (0..1024).map(|j| if selected(j) { 1 } else { 0 }).collect();
    let cls_h: Vec<u8> = (0..1024).map(|j| if active(j) { 1 } else { 0 }).collect();
    let rd = eliminate_groups_f5(rows.clone(), &cls_d, 2);
    let rh = eliminate_groups_f5(rows, &cls_h, 2);
    ([rd[0], rd[1]], [rh[0], rh[1]])
}

/// Direct F-linear check of the 280-column additive mask round map R and terminal map T_mask = D(alpha).
/// Must return [271, 1, 271] (conditioned dim 270) unconditionally for every alpha in F^10.
pub fn round_ranks_f5(alpha: &[F; 10]) -> [usize; 3] {
    let coefficient = |i: usize, j: usize, r: usize, k: usize| -> F {
        if i < r {
            if k == 0 {
                alpha[i].pow(j as u64).mul_m31(M31(1 << (9 - r)))
            } else {
                F::ZERO
            }
        } else if i == r {
            if j == k {
                F::from_m31(M31(1 << (9 - r)))
            } else {
                F::ZERO
            }
        } else if k == 0 {
            F::from_m31(M31((if j == 0 { 2 } else { 1 }) * (1 << (8 - r))))
        } else {
            F::ZERO
        }
    };
    let mut rounds: Vec<Vec<F>> = Vec::with_capacity(281);
    rounds.push(
        (0..280)
            .map(|j| F::from_m31(M31(512 * if j % 28 == 0 { 2 } else { 1 })))
            .collect(),
    );
    for r in 0..10 {
        for k in 0..28 {
            rounds.push(
                (0..280)
                    .map(|j| coefficient(j / 28, j % 28, r, k))
                    .collect(),
            );
        }
    }
    let terminal: Vec<Vec<F>> = vec![(0..280)
        .map(|j| alpha[j / 28].pow((j % 28) as u64))
        .collect()];
    let r = dense_rank_f5(rounds.clone());
    let f = dense_rank_f5(terminal.clone());
    rounds.extend(terminal);
    [r, f, dense_rank_f5(rounds)]
}

pub fn check_proof_guard_f5<H: Digest32>(
    public: Public<'_>,
    proof: &[u8],
    hash: H,
) -> Result<[usize; 3], Error> {
    let mut g = [F::ZERO; COLS];
    let p = PreparedF5::from_proof(public, proof, hash, &mut g)?;
    let w = PointWeightsF5::new(*p.point_alpha, &p.z)?;
    let r = ranks_joint_f5(&w, &w.materialize(p.kappa), p.gamma, p.alpha, &p.queries);
    if hiding_rank_f5(r) {
        Ok(r)
    } else {
        Err(Error::Rejected)
    }
}
'''

F5_PROVER_RS = r'''//! Native quintic F prover for width-16 (28-column: 26 base M31 + H + D) one-tx proofs.
//!
//! Features:
//! - Single-column F masking D (280 selected F entries + 744 spare F entries, inactive-balanced)
//! - Single-copy F helper H (214 active rows + 810 F-random inactive padding rows, inactive-balanced)
//! - Single-pass F payment constraint combination (theta in F)
//! - Full F sumcheck round challenges alpha[0..10]
//! - Counter-redraw OOD circle points z0, z1 in C(F) \ C(M31) (no fallback point)
//! - Active F-linear rank guard before publishing (retries on rejection)
//! - Chunked 2^24-fibre commitment builder (C1: 496 B/leaf, C2: 80 B/leaf, folded: 80 B/leaf)

use alloc::{vec, vec::Vec};
use aspis_core::digest::LegacyHashFn;
use aspis_core::field::quintic::{ordinary_sample_f, Quintic as F, QuinticCirclePoint};
use aspis_core::field::M31;
use aspis_core::r0::domain::{self, FibreIndex, Point};
use aspis_core::r0::encoder::eval_message;
use aspis_core::r0::fold::phi_inverse;
use aspis_core::r0::heap::filled;
use aspis_core::r0::{merkle, CodeField, FIBRE_COUNT};
use aspis_core::state_only_hiding::StateOnlyHidingContext;
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::{Digest32, HashFn};
use aspis_prover::state_only_entropy::StateOnlyAttemptSecrets;
use aspis_prover::state_only_hiding::{
    apply_pool_v1_pair_forest_mask_material_v1, InMemoryStateOnlyMaskNonceStore,
};
use aspis_statement::pool_v1::f5_copy::host_helper::build_pool_v1_pair_forest_copy_helper_f5;
use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};
use aspis_statement::pool_v1::pool_v1_pair_forest_copy_active_row_masks_v1;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use aspis_statement::pool_v1::pair_forest_trace::PoolV1PairForestMergedC1CompilationV1;
use crate::f5_format::{
    encode_record_f5, C1_LEAF_BYTES, C1_POINT_BYTES, C2_LEAF_BYTES, COLS, DOMAIN_TAG, F_BYTES,
    FOLDED_LEAF_BYTES, MAGIC, OFF_CERTIFICATE, QUERIES, SLOT_NODES,
};
use crate::f5_one_tx::build_certificate_and_hints_f5;
use crate::f5_rank::{fold_f5, hiding_rank_f5, ranks_joint_f5, selected};
use crate::f5_verify::{sample_ood_f_one, TranscriptF5};
use crate::f5_weights::{powers_f, PointWeightsF5};
use crate::multiproof::BinaryTree;
use crate::r1_wire;
use crate::transport::Variant;
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

const BLOCK: usize = 1 << 18;
const MAX_ATTEMPTS: u8 = 8;

struct EncodingDomainF5 {
    xy: Vec<Point<M31>>,
    levels: Vec<Vec<M31>>,
}

impl EncodingDomainF5 {
    fn new() -> Result<Self, Error> {
        let mut xy = filled(FIBRE_COUNT, Point { x: M31::ZERO, y: M31::ZERO })
            .map_err(|_| Error::Allocation)?;
        for u in 0..FIBRE_COUNT {
            xy[u] = domain::fibre_point(FibreIndex::new(u).map_err(|_| Error::Allocation)?);
        }
        let mut levels = Vec::with_capacity(9);
        let mut first = filled(FIBRE_COUNT, M31::ZERO).map_err(|_| Error::Allocation)?;
        for u in 0..FIBRE_COUNT {
            first[u] = xy[u].x.mul(xy[u].x).double().sub(M31::ONE);
        }
        levels.push(first);
        for d in 0..8 {
            let prev = &levels[d];
            let mut next = filled(prev.len() / 2, M31::ZERO).map_err(|_| Error::Allocation)?;
            for j in 0..next.len() {
                next[j] = prev[2 * j].mul(prev[2 * j]).double().sub(M31::ONE);
            }
            levels.push(next);
        }
        Ok(Self { xy, levels })
    }

    fn slice_block(&self, start: usize, end: usize) -> Self {
        let mut levels = Vec::with_capacity(9);
        for (depth, level) in self.levels.iter().enumerate() {
            levels.push(level[start >> depth..end >> depth].to_vec());
        }
        Self {
            xy: self.xy[start..end].to_vec(),
            levels,
        }
    }

    fn evaluate<T: CodeField>(&self, coeffs: &[T], depth: usize) -> Result<Vec<T>, Error> {
        let count = self.levels[depth].len();
        if coeffs.len() == 1 {
            return filled(count, coeffs[0]).map_err(|_| Error::Allocation);
        }
        let half = coeffs.len() / 2;
        let mut even = Vec::with_capacity(half);
        let mut odd = Vec::with_capacity(half);
        for j in 0..half {
            even.push(coeffs[2 * j]);
            odd.push(coeffs[2 * j + 1]);
        }
        let a = self.evaluate(&even, depth + 1)?;
        let b = self.evaluate(&odd, depth + 1)?;
        let mut out = filled(count, T::ZERO).map_err(|_| Error::Allocation)?;
        let lvl = &self.levels[depth];
        for j in 0..count {
            out[j] = a[j >> 1].add(b[j >> 1].mul(T::from_m31(lvl[j])));
        }
        Ok(out)
    }

    fn encode<T: CodeField>(&self, message: &[T; 1024]) -> Result<Vec<T>, Error> {
        let mut ch = Vec::with_capacity(4);
        for s in 0..4 {
            let mut c = [T::ZERO; 256];
            for j in 0..256 {
                c[j] = message[4 * j + s];
            }
            ch.push(self.evaluate(&c, 0)?);
        }
        let mut word = filled(4 * self.xy.len(), T::ZERO).map_err(|_| Error::Allocation)?;
        for u in 0..self.xy.len() {
            let vals = phi_inverse(
                T::from_m31(self.xy[u].x),
                T::from_m31(self.xy[u].y),
                [ch[0][u], ch[1][u], ch[2][u], ch[3][u]],
            );
            word[4 * u..4 * u + 4].copy_from_slice(&vals);
        }
        Ok(word)
    }
}

fn eval_q1_at(q1: &[F], u_idx: usize) -> F {
    let x0 = crate::fast_domain::line_node(FibreIndex::new(u_idx).unwrap());
    let mut basis = [M31::ONE; 256];
    let mut x = x0;
    for bit in 0..8 {
        let n = 1usize << bit;
        for j in 0..n {
            basis[n + j] = basis[j].mul(x);
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    let mut acc = F::ZERO;
    for j in 0..256 {
        acc = acc.add(q1[j].mul_m31(basis[j]));
    }
    acc
}

fn derive_salts<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    tag: u8,
) -> Vec<[u8; 32]> {
    let seed = hash.digest(&[b"UNPROVED:V2:F5:LEAF-SALTS", nonce, ctx_bytes, &[tag]]);
    let mut out = Vec::with_capacity(FIBRE_COUNT);
    for u in 0..FIBRE_COUNT {
        out.push(hash.digest(&[&seed, &(u as u32).to_le_bytes()]));
    }
    out
}

fn inactive_sum_f(values: &[F; 1024], masks: &[u16; 64]) -> F {
    let mut sum = F::ZERO;
    for row in 0..1024 {
        if masks[row >> 4] & (1u16 << (row & 15)) == 0 {
            sum = sum.add(values[row]);
        }
    }
    sum
}

fn derive_f5_column<H: Digest32>(
    hash: H,
    domain_sep: &[u8],
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
) -> [F; 1024] {
    let seed = hash.digest(&[domain_sep, nonce, ctx_bytes]);
    let mut out = [F::ZERO; 1024];
    for row in 0..1024 {
        let block = hash.digest(&[&seed, &(row as u32).to_le_bytes()]);
        out[row] = ordinary_sample_f(&block);
    }
    out
}

fn derive_balanced_d<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> [F; 1024] {
    let mut d = derive_f5_column(hash, b"UNPROVED:V2:F5:MASK-D", nonce, ctx_bytes);
    // Find an inactive row whose S2 coefficient index is NOT in the 280 selected mask indices.
    let mut fix_row = None;
    for j in 0..1024 {
        if !selected(j) {
            let r = Variant::S2.row(j);
            if masks[r >> 4] & (1u16 << (r & 15)) == 0 {
                fix_row = Some(r);
                break;
            }
        }
    }
    let fix = fix_row.expect("inactive spare row for D");
    let sum = inactive_sum_f(&d, masks);
    d[fix] = d[fix].sub(sum);
    debug_assert_eq!(inactive_sum_f(&d, masks), F::ZERO);
    d
}

fn derive_balanced_h_padding<H: Digest32>(
    hash: H,
    nonce: &[u8; 32],
    ctx_bytes: &[u8],
    masks: &[u16; 64],
) -> [F; 1024] {
    let mut pad = derive_f5_column(hash, b"UNPROVED:V2:F5:H-PAD", nonce, ctx_bytes);
    let mut last_inactive = 0usize;
    for row in 0..1024 {
        if masks[row >> 4] & (1u16 << (row & 15)) != 0 {
            pad[row] = F::ZERO;
        } else {
            last_inactive = row;
        }
    }
    let sum = inactive_sum_f(&pad, masks);
    pad[last_inactive] = pad[last_inactive].sub(sum);
    debug_assert_eq!(inactive_sum_f(&pad, masks), F::ZERO);
    pad
}

fn cube_sum_f(coeffs: &[F; 1024]) -> F {
    let mut sum = F::ZERO;
    for i in 0..10 {
        let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
        let mut s = F::ZERO;
        for j in 0..28 {
            let k = start + j + 2 * (j / 14);
            s = s.add(coeffs[k]);
        }
        s = s.add(coeffs[start]);
        sum = sum.add(s);
    }
    sum.mul_m31(M31(512))
}

/// Interpolate a degree-27 polynomial over F from its values at 0, 1, ..., 27.
fn interpolate_28_f(values: &[F; 28]) -> [F; 28] {
    let mut poly = [F::ZERO; 28];
    for i in 0..28 {
        let mut basis = [F::ZERO; 28];
        basis[0] = F::ONE;
        let mut denom = M31::ONE;
        let mut deg = 0usize;
        for j in 0..28 {
            if i == j {
                continue;
            }
            let diff = if i > j {
                M31((i - j) as u32)
            } else {
                M31(aspis_core::field::P - (j - i) as u32)
            };
            denom = denom.mul(diff);
            let neg_j = if j == 0 {
                M31::ZERO
            } else {
                M31(aspis_core::field::P - j as u32)
            };
            for d in (0..=deg).rev() {
                let c = basis[d];
                basis[d + 1] = basis[d + 1].add(c);
                basis[d] = c.mul_m31(neg_j);
            }
            deg += 1;
        }
        let inv = denom.try_inv().unwrap();
        let weight = values[i].mul_m31(inv);
        for d in 0..28 {
            poly[d] = poly[d].add(basis[d].mul(weight));
        }
    }
    poly
}

fn eval_poly_28_f(poly: &[F; 28], x: F) -> F {
    let mut acc = poly[27];
    for j in (0..27).rev() {
        acc = acc.mul_add(x, poly[j]);
    }
    acc
}

fn boundary_sum_28_f(poly: &[F; 28]) -> F {
    let mut sum = poly[0];
    for c in poly {
        sum = sum.add(*c);
    }
    sum
}

struct FoldedF5 {
    plain: Vec<F>,
    absorbed: Vec<F>,
    size: usize,
}

impl FoldedF5 {
    fn new(columns: &[Vec<F>; COLS]) -> Self {
        let mut plain = Vec::with_capacity(COLS * 1024);
        for lane in 0..COLS {
            plain.extend_from_slice(&columns[lane]);
        }
        Self {
            absorbed: plain.clone(),
            plain,
            size: 1024,
        }
    }

    fn fold(&mut self, round: u32, r: F) {
        let abs_r = if round == 6 || round == 7 {
            F::ONE.sub(r)
        } else {
            r
        };
        let half = self.size / 2;
        let fold_one = |table: &[F], ch: F| -> Vec<F> {
            let mut out = Vec::with_capacity(COLS * half);
            for lane in 0..COLS {
                let base = lane * self.size;
                for i in 0..half {
                    let lo = table[base + i];
                    let hi = table[base + half + i];
                    out.push(lo.add(ch.mul(hi.sub(lo))));
                }
            }
            out
        };
        self.plain = fold_one(&self.plain, r);
        self.absorbed = fold_one(&self.absorbed, abs_r);
        self.size = half;
    }
}

fn line_values_f5(table: &[F], size: usize, sample: u32, flip: bool) -> Vec<F> {
    let half = size / 2;
    let mut out = Vec::with_capacity(COLS * half);
    let s = M31(sample);
    for lane in 0..COLS {
        let base = lane * size;
        for i in 0..half {
            let lo = table[base + i];
            let hi = table[base + half + i];
            let step = hi.sub(lo).mul_m31(s);
            out.push(if flip { hi.sub(step) } else { lo.add(step) });
        }
    }
    out
}

fn gather_lane_claims_f5(table: &[F], half: usize, index: usize) -> [F; COLS] {
    core::array::from_fn(|lane| table[lane * half + index])
}

fn carried_claims_f5(columns: &[Vec<F>; COLS], q: &[F; 10]) -> [F; COLS] {
    let mut trailing = 0usize;
    while trailing < 10 && (q[9 - trailing] == F::ZERO || q[9 - trailing] == F::ONE) {
        trailing += 1;
    }
    let prefix_len = 10 - trailing;
    let mut suffix = 0usize;
    for c in prefix_len..10 {
        suffix = (suffix << 1) | usize::from(q[c] == F::ONE);
    }
    let mut weights = Vec::with_capacity(1usize << prefix_len);
    weights.push(F::ONE);
    for c in 0..prefix_len {
        let mut next = Vec::with_capacity(2 * weights.len());
        for &w in &weights {
            let hi = w.mul(q[c]);
            next.push(w.sub(hi));
            next.push(hi);
        }
        weights = next;
    }
    core::array::from_fn(|lane| {
        let mut sum = F::ZERO;
        for (p, &w) in weights.iter().enumerate() {
            sum = sum.add(w.mul(columns[lane][(p << trailing) | suffix]));
        }
        sum
    })
}

fn point_claims_f5(columns: &[Vec<F>; COLS], alpha: &[F; 10]) -> [[F; COLS]; 3] {
    let pts = [*alpha, successor_point_f(alpha), xor12_point_f(alpha)];
    core::array::from_fn(|k| carried_claims_f5(columns, &pts[k]))
}

fn prove_sumcheck_f5<H, C>(
    hash: H,
    state: &mut [u8; 32],
    bytes: &mut Vec<u8>,
    initial_claim: F,
    columns: &[Vec<F>; COLS],
    compose: &mut C,
) -> Result<([F; 10], F), Error>
where
    H: Digest32,
    C: FnMut(&[[F; COLS]; 3], &[F; 10]) -> Result<F, Error>,
{
    let mut tables = FoldedF5::new(columns);
    let mut point = [F::ZERO; 10];
    let mut running = initial_claim;
    for round in 0..10u32 {
        let remaining = 9 - round;
        let half = 1usize << remaining;
        let mut flips = 0usize;
        if round < 6 {
            flips |= 8;
        }
        if round < 7 {
            flips |= 4;
        }
        let flip_here = round == 6 || round == 7;
        let mut values = [F::ZERO; 28];
        for sample in 0..28u32 {
            point[round as usize] = F::from_m31(M31(sample));
            let plain = line_values_f5(&tables.plain, tables.size, sample, false);
            let absorbed = line_values_f5(&tables.absorbed, tables.size, sample, flip_here);
            let mut sum = F::ZERO;
            for assignment in 0..half {
                for bit in 0..remaining {
                    let coord = (round + 1 + bit) as usize;
                    let set = ((assignment >> (remaining - 1 - bit)) & 1) == 1;
                    point[coord] = if set { F::ONE } else { F::ZERO };
                }
                let next = if assignment + 1 < half {
                    gather_lane_claims_f5(&plain, half, assignment + 1)
                } else {
                    carried_claims_f5(columns, &successor_point_f(&point))
                };
                let claims = [
                    gather_lane_claims_f5(&plain, half, assignment),
                    next,
                    gather_lane_claims_f5(&absorbed, half, assignment ^ flips),
                ];
                sum = sum.add(compose(&claims, &point)?);
            }
            values[sample as usize] = sum;
        }
        let poly = interpolate_28_f(&values);
        if boundary_sum_28_f(&poly) != running {
            return Err(Error::Semantic);
        }
        let mut payload = Vec::with_capacity(28 * F_BYTES);
        for c in &poly {
            payload.extend_from_slice(&c.to_le_bytes());
        }
        let row = 15 + round as u8;
        let framed = encode_record_f5(row, &payload)?;
        let absorbed = hash.digest(&[state, &[0, 0xa0 + row], &framed]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let x = ordinary_sample_f(&block);
        *state = hash.digest(&[&absorbed, &[2]]);
        bytes.extend_from_slice(&framed);
        point[round as usize] = x;
        running = eval_poly_28_f(&poly, x);
        if round < 9 {
            tables.fold(round, x);
        }
    }
    Ok((point, running))
}

fn round_poly_f5(q: &[F], w: &[F]) -> [F; 7] {
    assert_eq!(q.len(), w.len());
    let mut c = [F::ZERO; 7];
    for d in 0..q.len() / 4 {
        for s in 0..4 {
            for t in 0..4 {
                c[s + PERM[t]] = c[s + PERM[t]].add(q[4 * d + s].mul(w[4 * d + t]));
            }
        }
    }
    for x in &mut c {
        *x = x.mul_m31(QUARTER);
    }
    c
}

fn encode_f_slice(vals: &[F]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * F_BYTES);
    for v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}

fn distinct_sorted(queries: &[u32; QUERIES], folded: bool) -> Vec<u32> {
    let mut out: Vec<u32> = queries
        .iter()
        .map(|&u| if folded { u / 4 } else { u })
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

fn commit_c1_f5<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    base_coeffs: &[[M31; 1024]; 26],
    d_coeffs: &[F; 1024],
    salts: &[[u8; 32]],
) -> Result<BinaryTree, Error> {
    let mut leaves = filled(FIBRE_COUNT, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let mut base_words: Vec<Vec<M31>> = Vec::with_capacity(26);
        for col in base_coeffs {
            base_words.push(part.encode(col)?);
        }
        let d_word = part.encode(d_coeffs)?;
        let mut leaf_buf = [0u8; C1_LEAF_BYTES];
        for u in 0..BLOCK {
            let mut at = 0usize;
            for s in 0..4 {
                let idx = 4 * u + s;
                for w in &base_words {
                    leaf_buf[at..at + 4].copy_from_slice(&w[idx].0.to_le_bytes());
                    at += 4;
                }
                leaf_buf[at..at + 20].copy_from_slice(&d_word[idx].to_le_bytes());
                at += 20;
            }
            debug_assert_eq!(at, C1_LEAF_BYTES);
            leaves[start + u] =
                private_leaf_hash_with_digest(hash, merkle::C1_TAG, &leaf_buf, &salts[start + u]);
        }
    }
    BinaryTree::new(hash, leaves).ok_or(Error::Allocation)
}

fn commit_c2_f5<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    h_coeffs: &[F; 1024],
    salts: &[[u8; 32]],
) -> Result<BinaryTree, Error> {
    let mut leaves = filled(FIBRE_COUNT, [0u8; 32]).map_err(|_| Error::Allocation)?;
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let h_word = part.encode(h_coeffs)?;
        let mut leaf_buf = [0u8; C2_LEAF_BYTES];
        for u in 0..BLOCK {
            for s in 0..4 {
                leaf_buf[20 * s..20 * (s + 1)].copy_from_slice(&h_word[4 * u + s].to_le_bytes());
            }
            leaves[start + u] =
                private_leaf_hash_with_digest(hash, merkle::C2_TAG, &leaf_buf, &salts[start + u]);
        }
    }
    BinaryTree::new(hash, leaves).ok_or(Error::Allocation)
}

fn commit_folded_f5<H: Digest32>(
    hash: H,
    domain: &EncodingDomainF5,
    q1: &[F],
    salts: &[[u8; 32]],
) -> Result<BinaryTree, Error> {
    let mut leaves = filled(FIBRE_COUNT, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let word = part.evaluate(q1, 0)?;
        let mut buf = [0u8; FOLDED_LEAF_BYTES];
        for local_u in 0..(BLOCK / 4) {
            let u = (start / 4) + local_u;
            for s in 0..4 {
                buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
            }
            leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salts[u]);
        }
    }
    for u in (1usize << 22)..FIBRE_COUNT {
        leaves[u] = private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salts[u]);
    }
    BinaryTree::new(hash, leaves).ok_or(Error::Allocation)
}

fn open_fibre_f5(
    u: FibreIndex,
    base_coeffs: &[[M31; 1024]; 26],
    h_coeffs: &[F; 1024],
    d_coeffs: &[F; 1024],
) -> ([u8; C1_LEAF_BYTES], [u8; C2_LEAF_BYTES]) {
    let pt: Point<M31> = domain::fibre_point(u);
    let mut basis = [M31::ONE; 256];
    let mut x = pt.x.mul(pt.x).double().sub(M31::ONE);
    for bit in 0..8 {
        let n = 1usize << bit;
        for j in 0..n {
            basis[n + j] = basis[j].mul(x);
        }
        x = x.mul(x).double().sub(M31::ONE);
    }
    let mut c1_buf = [0u8; C1_LEAF_BYTES];
    for (col_idx, coeff) in base_coeffs.iter().enumerate() {
        let mut ch = [M31::ZERO; 4];
        for (j, &b) in basis.iter().enumerate() {
            for k in 0..4 {
                ch[k] = ch[k].add(coeff[4 * j + k].mul(b));
            }
        }
        let vals = phi_inverse(pt.x, pt.y, ch);
        for s in 0..4 {
            let off = s * C1_POINT_BYTES + 4 * col_idx;
            c1_buf[off..off + 4].copy_from_slice(&vals[s].0.to_le_bytes());
        }
    }
    let eval_f_col = |coeff: &[F; 1024]| -> [F; 4] {
        let mut ch = [F::ZERO; 4];
        for (j, &b) in basis.iter().enumerate() {
            for k in 0..4 {
                ch[k] = ch[k].add(coeff[4 * j + k].mul_m31(b));
            }
        }
        phi_inverse(F::from_m31(pt.x), F::from_m31(pt.y), ch)
    };
    let d_vals = eval_f_col(d_coeffs);
    for s in 0..4 {
        let off = s * C1_POINT_BYTES + 26 * 4;
        c1_buf[off..off + 20].copy_from_slice(&d_vals[s].to_le_bytes());
    }
    let h_vals = eval_f_col(h_coeffs);
    let mut c2_buf = [0u8; C2_LEAF_BYTES];
    for s in 0..4 {
        c2_buf[20 * s..20 * (s + 1)].copy_from_slice(&h_vals[s].to_le_bytes());
    }
    (c1_buf, c2_buf)
}

fn prove_f5_attempt<H: Digest32>(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    domain: &EncodingDomainF5,
    hash: H,
    raw_hash: HashFn,
    seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 3]), Error> {
    let public_bytes = public.public_bytes().map_err(|_| Error::Semantic)?;
    let fixture_secret = |dom: &[u8]| -> [u8; 32] {
        raw_hash(&[dom, seed, &public_bytes, &[Variant::S2.tag()]])
    };
    let context = StateOnlyHidingContext::pool_v1_pair_forest_v1(
        raw_hash(&[&public_bytes]),
        fixture_secret(b"UNPROVED:V2:F5:fixture-mask-nonce"),
    );
    let ctx_bytes = context.encode();
    let binding = raw_hash(&[
        b"UNPROVED:V2:F5:PRIVATE-ATTEMPT",
        &public_bytes,
        &[Variant::S2.tag()],
        &ctx_bytes,
    ]);
    let attempt = StateOnlyAttemptSecrets::deterministic_spend_fixture(
        context.mask_nonce,
        fixture_secret(b"UNPROVED:V2:F5:fixture-field-entropy"),
        fixture_secret(b"UNPROVED:V2:F5:fixture-leaf-seed"),
    );
    let mut nonce_store = InMemoryStateOnlyMaskNonceStore::default();
    let (reserved, material) = attempt
        .reserve_and_build_pool_v1_pair_forest_mask_material_v1_with_digest(
            hash,
            binding,
            context,
            &mut nonce_store,
        )
        .map_err(|_| Error::Semantic)?;
    let mut noised_c1 = compiled.semantic_c1.clone();
    let applied = apply_pool_v1_pair_forest_mask_material_v1(&mut noised_c1, material)
        .map_err(|_| Error::Semantic)?;
    let masks = pool_v1_pair_forest_copy_active_row_masks_v1().map_err(|_| Error::Semantic)?;

    let d_rows = derive_balanced_d(hash, &reserved.mask_nonce(), &ctx_bytes, &masks);
    let h_pad_rows = derive_balanced_h_padding(hash, &reserved.mask_nonce(), &ctx_bytes, &masks);

    let base_rows: [[M31; 1024]; 26] = core::array::from_fn(|i| {
        let src: &[M31] = if i < 16 {
            &noised_c1.c1[i]
        } else {
            &applied.mask_only_c1[i - 16]
        };
        src.try_into().unwrap()
    });
    let base_coeffs: [[M31; 1024]; 26] =
        core::array::from_fn(|i| Variant::S2.coefficients(&base_rows[i]));
    let d_coeffs = Variant::S2.coefficients(&d_rows);

    let c1_salts = derive_salts(hash, &reserved.mask_nonce(), &ctx_bytes, merkle::C1_TAG);
    let c2_salts = derive_salts(hash, &reserved.mask_nonce(), &ctx_bytes, merkle::C2_TAG);
    let folded_salts = derive_salts(hash, &reserved.mask_nonce(), &ctx_bytes, 0x72);

    let c1_tree = commit_c1_f5(hash, domain, &base_coeffs, &d_coeffs, &c1_salts)?;
    let c1_root = c1_tree.root();

    let mut sem_bytes = Vec::with_capacity(crate::f5_format::SEMANTIC_BYTES);
    sem_bytes.extend_from_slice(&c1_root);
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        &c1_root,
    ]);
    let absorb_sample = |row: u8, payload: &[u8], st: &mut [u8; 32], buf: &mut Vec<u8>| -> Result<F, Error> {
        let framed = encode_record_f5(row, payload)?;
        let absorbed = hash.digest(&[st, &[0, 0xa0 + row], &framed]);
        let block = hash.digest(&[&absorbed, &[1]]);
        *st = hash.digest(&[&absorbed, &[2]]);
        buf.extend_from_slice(&framed);
        Ok(ordinary_sample_f(&block))
    };

    let mut wide = [F::ZERO; 15];
    wide[13] = absorb_sample(0, &[], &mut state, &mut sem_bytes)?; // lambda
    wide[14] = absorb_sample(1, &[], &mut state, &mut sem_bytes)?; // chi

    let h_active = build_pool_v1_pair_forest_copy_helper_f5(
        &compiled.trace,
        public.transition().live_snapshot.next_pair_index,
        wide[13],
        wide[14],
    )
    .map_err(|_| Error::Semantic)?;
    let h_rows: [F; 1024] = core::array::from_fn(|r| h_active[r].add(h_pad_rows[r]));
    let h_coeffs = Variant::S2.coefficients(&h_rows);
    let c2_tree = commit_c2_f5(hash, domain, &h_coeffs, &c2_salts)?;
    let c2_root = c2_tree.root();

    wide[12] = absorb_sample(2, &c2_root, &mut state, &mut sem_bytes)?; // theta
    for row in 3..14u8 {
        wide[(row - 3) as usize] = absorb_sample(row, &[], &mut state, &mut sem_bytes)?;
    }

    let mask_sum = cube_sum_f(&d_coeffs);
    wide[11] = absorb_sample(14, &mask_sum.to_le_bytes(), &mut state, &mut sem_bytes)?; // eta

    let columns_rows: [Vec<F>; COLS] = core::array::from_fn(|l| {
        if l < 26 {
            base_rows[l].iter().map(|&v| F::from_m31(v)).collect()
        } else if l == 26 {
            h_rows.to_vec()
        } else {
            d_rows.to_vec()
        }
    });
    let mask_at = |x: &[F; 10]| -> F {
        let mut sum = F::ZERO;
        for i in 0..10 {
            let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
            let mut val = F::ZERO;
            for j in (0..28).rev() {
                let k = start + j + 2 * (j / 14);
                val = val.mul_add(x[i], d_coeffs[k]);
            }
            sum = sum.add(val);
        }
        sum
    };

    let (alpha, final_val) = prove_sumcheck_f5(
        hash,
        &mut state,
        &mut sem_bytes,
        mask_sum,
        &columns_rows,
        &mut |claims, x| {
            let term = public
                .terminal_f5(claims, x, &wide)
                .map_err(|_| Error::Semantic)?;
            Ok(mask_at(x).add(wide[11].mul(term)))
        },
    )?;

    let claims = point_claims_f5(&columns_rows, &alpha);
    let term_check = public
        .terminal_f5(&claims, &alpha, &wide)
        .map_err(|_| Error::Semantic)?;
    if final_val != mask_at(&alpha).add(wide[11].mul(term_check)) {
        return Err(Error::Semantic);
    }

    let all_coeffs: [[F; 1024]; COLS] = core::array::from_fn(|l| {
        if l < 26 {
            core::array::from_fn(|j| F::from_m31(base_coeffs[l][j]))
        } else if l == 26 {
            h_coeffs
        } else {
            d_coeffs
        }
    });

    let extras: [F; COLS] = core::array::from_fn(|l| {
        let coeff = &all_coeffs[l];
        let mut sum = F::ZERO;
        for i in 0..10 {
            let start = if i < 8 { 64 + 32 * i } else { 960 + 32 * (i - 8) };
            for j in 0..28 {
                let k = start + j + 2 * (j / 14);
                sum = sum.add(alpha[i].pow(j as u64).mul(coeff[k]));
            }
        }
        sum
    });
    debug_assert_eq!(mask_at(&alpha), extras[27]);

    let mut payload25 = Vec::with_capacity(4 * COLS * F_BYTES);
    for c_row in &claims {
        for v in c_row {
            payload25.extend_from_slice(&v.to_le_bytes());
        }
    }
    for v in &extras {
        payload25.extend_from_slice(&v.to_le_bytes());
    }
    let rec25 = encode_record_f5(25, &payload25)?;
    let (z0, state1) = sample_ood_f_one(state, 25, &rec25, hash).ok_or(Error::Rejected)?;
    sem_bytes.extend_from_slice(&rec25);

    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {
        let p = Point { x: pt.x, y: pt.y };
        core::array::from_fn(|l| eval_message(&all_coeffs[l], p))
    };
    let endpoint = eval_at_ood(z0);
    let rec26 = encode_record_f5(26, &encode_f_slice(&endpoint))?;
    let (z1, state2) = sample_ood_f_one(state1, 26, &rec26, hash).ok_or(Error::Rejected)?;
    if z0 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec26);
    debug_assert_eq!(sem_bytes.len(), crate::f5_format::SEMANTIC_BYTES);

    let y1 = eval_at_ood(z1);
    let y1_bytes = encode_f_slice(&y1);

    let mut t = TranscriptF5::new(hash, state2, Variant::S2);
    let gamma = t.scalar_f(27, &y1_bytes, true);
    let gp = powers_f::<COLS>(gamma);

    let mut q = vec![F::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = all_coeffs[0][j];
        for l in 1..COLS {
            acc = acc.add(gp[l].mul(all_coeffs[l][j]));
        }
        q[j] = acc;
    }

    let w = PointWeightsF5::new(alpha, &[z0, z1])?;
    let mut inactive = F::ZERO;
    for j in 0..1024 {
        let w0 = w.raw(0, j);
        if w0 != F::ZERO {
            inactive = inactive.add(q[j]);
        }
    }
    let inactive_bytes = inactive.to_le_bytes();
    let kappa = t.scalar_f(28, &inactive_bytes, false);
    let weights = w.materialize(kappa);
    let c0 = round_poly_f5(&q, &weights);
    let c0_bytes = encode_f_slice(&c0);
    let alpha0 = t.scalar_f(29, &c0_bytes, false);
    let q1 = fold_f5(&q, alpha0, false);
    let w1 = fold_f5(&weights, alpha0, true);

    let folded_tree = commit_folded_f5(hash, domain, &q1, &folded_salts)?;
    let folded_root = folded_tree.root();
    let c1 = round_poly_f5(&q1, &w1);
    let c1_bytes = encode_f_slice(&c1);
    let mut payload30 = Vec::with_capacity(32 + c1_bytes.len());
    payload30.extend_from_slice(&folded_root);
    payload30.extend_from_slice(&c1_bytes);
    let alpha1 = t.scalar_f(30, &payload30, false);

    let final_message = fold_f5(&q1, alpha1, false);
    let final_bytes = encode_f_slice(&final_message);
    let queries = t.queries(31, &final_bytes)?;
    let _rho = t.scalar_f(32, &[], false);

    // Active F-linear rank guard before publishing!
    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);
    if !hiding_rank_f5(rank_triple) {
        return Err(Error::Rejected);
    }

    // Assemble header..nodes prefix (OFF_CERTIFICATE bytes), then append certificate & geometry hints.
    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);
    prefix.extend_from_slice(MAGIC);
    prefix.push(Variant::S2.tag());
    prefix.extend_from_slice(&[0u8; 7]);
    prefix.extend_from_slice(&sem_bytes);
    prefix.extend_from_slice(&y1_bytes);
    prefix.extend_from_slice(&inactive_bytes);
    prefix.extend_from_slice(&c0_bytes);
    prefix.extend_from_slice(&folded_root);
    prefix.extend_from_slice(&c1_bytes);
    prefix.extend_from_slice(&final_bytes);

    for &query in &queries {
        let u = FibreIndex::new(query as usize).map_err(|_| Error::Query)?;
        let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h_coeffs, &d_coeffs);
        prefix.extend_from_slice(&c1_leaf);
        prefix.extend_from_slice(&c2_leaf);
        prefix.extend_from_slice(&c1_salts[u.get()]);
        prefix.extend_from_slice(&c2_salts[u.get()]);
        let f_idx = u.get() / 4;
        for s in 0..4 {
            let v = eval_q1_at(&q1, 4 * f_idx + s);
            prefix.extend_from_slice(&v.to_le_bytes());
        }
        prefix.extend_from_slice(&folded_salts[f_idx]);
    }

    let c_indices = distinct_sorted(&queries, false);
    let f_indices = distinct_sorted(&queries, true);
    for (tree, indices, cap) in [
        (&c1_tree, &c_indices, SLOT_NODES[0]),
        (&c2_tree, &c_indices, SLOT_NODES[1]),
        (&folded_tree, &f_indices, SLOT_NODES[2]),
    ] {
        let mp = tree.multiproof(indices).ok_or(Error::Merkle)?;
        let slot_bytes = cap * 32;
        if mp.len() > slot_bytes {
            return Err(Error::Merkle);
        }
        prefix.extend_from_slice(&mp);
        prefix.resize(prefix.len() + (slot_bytes - mp.len()), 0u8);
    }
    debug_assert_eq!(prefix.len(), OFF_CERTIFICATE);

    let full = build_certificate_and_hints_f5(public, &prefix, hash)?;
    Ok((full, rank_triple))
}

/// Complete native-F5 fixture prover with active F-linear rank guard and deterministic retry.
pub fn prove_f5_fixture_with_ranks(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    variant: Variant,
    raw_hash: HashFn,
    fixture_seed: &[u8; 32],
) -> Result<(Vec<u8>, [usize; 3], u8), Error> {
    if variant != Variant::S2 {
        return Err(Error::Semantic);
    }
    let hash = LegacyHashFn(raw_hash);
    let domain = EncodingDomainF5::new()?;
    for attempt in 0..MAX_ATTEMPTS {
        let seed = if attempt == 0 {
            *fixture_seed
        } else {
            raw_hash(&[b"UNPROVED:V2:F5:RETRY", fixture_seed, &[attempt]])
        };
        match prove_f5_attempt(public, compiled, &domain, hash, raw_hash, &seed) {
            Ok((proof, ranks)) => return Ok((proof, ranks, attempt)),
            Err(Error::Rejected) => continue,
            Err(e) => return Err(e),
        }
    }
    Err(Error::AttemptsExhausted)
}

pub fn prove_f5_fixture(
    public: Public<'_>,
    compiled: &PoolV1PairForestMergedC1CompilationV1,
    variant: Variant,
    raw_hash: HashFn,
    fixture_seed: &[u8; 32],
) -> Result<Vec<u8>, Error> {
    prove_f5_fixture_with_ranks(public, compiled, variant, raw_hash, fixture_seed).map(|(p, _, _)| p)
}
'''


def edit_once(path: Path, old: str, new: str) -> None:
    s = path.read_text()
    cnt = s.count(old)
    assert cnt == 1, (str(path), cnt, old[:120])
    path.write_text(s.replace(old, new, 1))


def main() -> None:
    src = Path("crates/aspis-r1-cost-probe/src")
    (src / "f5_rank.rs").write_text(F5_RANK_RS)
    (src / "f5_prover.rs").write_text(F5_PROVER_RS)

    edit_once(
        src / "lib.rs",
        "pub mod f5_one_tx;",
        "pub mod f5_one_tx;\n#[cfg(feature = \"prover\")]\npub mod f5_rank;\n#[cfg(feature = \"prover\")]\npub mod f5_prover;",
    )

    # Wire stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs if present (build-host simulator harness)
    stage_bin = Path("stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage2.rs")
    if stage_bin.exists():
        edit_once(
            stage_bin,
            "use aspis_r1_cost_probe::{prover, transport::Variant, verifier::candidate::one_tx};",
            "use aspis_r1_cost_probe::{f5_one_tx as one_tx, f5_prover, transport::Variant};",
        )
        edit_once(
            stage_bin,
            "    let pinned=checked(prover::prove_point_fixture(f.public(),&f.compiled,Variant::S2,HOST_HASH,&[1;32]))?;\n"
            "    let hash = LegacyHashFn(HOST_HASH);\n"
            "    let proof = checked(one_tx::pack(f.public(), &pinned, hash))?;\n"
            "    checked(one_tx::verify(f.public(), &proof, hash, None))?;",
            "    let hash = LegacyHashFn(HOST_HASH);\n"
            "    let proof = checked(f5_prover::prove_f5_fixture(f.public(), &f.compiled, Variant::S2, HOST_HASH, &[1; 32]))?;\n"
            "    checked(one_tx::verify(f.public(), &proof, hash, None))?;",
        )
        edit_once(
            stage_bin,
            "                let tx = transaction(&s, ix.clone(), 1_400_000)?;",
            "                let limit = if std::env::var_os(\"DIAG\").is_some() { 2_000_000 } else { 1_299_999 };\n"
            "                let tx = transaction(&s, ix.clone(), limit)?;",
        )
        edit_once(
            stage_bin,
            "                    .send_transaction(transaction(&s, ix, 1_399_999)?)",
            "                    .send_transaction(transaction(&s, ix, limit - 1)?)",
        )
        edit_once(
            stage_bin,
            "                \"transaction_cu\":measured.compute_units_consumed,\"token_cpi_count\":token_calls,\"transaction_bytes\":wire,\"proof_sha256\":f.proof_sha,",
            "                \"signed_cu_limit\":limit,\"proof_bytes\":one_tx::format::PROOF_BYTES,\"return_data_sha256\":sha(&measured.return_data.data),\"transaction_cu\":measured.compute_units_consumed,\"token_cpi_count\":token_calls,\"transaction_bytes\":wire,\"proof_sha256\":f.proof_sha,",
        )
    stage1 = Path("stage/proofs/emission/r1-cost-probe/src/bin/relayer_stage1.rs")
    if stage1.exists():
        edit_once(
            stage1,
            "        proof.len() == aspis_r1_cost_probe::verifier::candidate::one_tx::format::PROOF_BYTES,",
            "        proof.len() == aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES,",
        )
    print("Applied f5_prover.py cleanly.")


if __name__ == "__main__":
    main()
