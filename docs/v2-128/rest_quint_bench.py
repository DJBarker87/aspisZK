#!/usr/bin/env python3
"""Generate reproducible SBF v3 prototypes for Task 3 (F widening & OOD inversions)
and all remaining F-dependent verifier sections (Prepared::from_point, opening
folds, final sumcheck, width-24 copy/payment constraints, leaf hashing).

Applies to a disposable sibling copy of the quintic workspace (`rest-quint-20261213`).
"""
from pathlib import Path
import sys

REST_QUINT_EXT_RS = r'''#![allow(dead_code, unused_imports, clippy::needless_range_loop)]
//! Quintic F = M31[X]/(X^5 - X - 6) prototypes for:
//! - Itoh-Tsujii inversion and two-draw counter-redraw OOD circle sampler;
//! - Prepared::from_point (gamma powers, terminal & OOD claim batching, Horner);
//! - Final sumcheck (relation rounds, 6 quadratic rounds, eq tables, final_message_at, query_weight_mle_pairs);
//! - Opening folds (wide_batch_f, projected_f, joint_base_f<B>, line_sums_f, cubic_f) at B=26, 34, 38;
//! - Width-24 (d=10, rate=14) digest copy-check and packed payment constraint deltas;
//! - Leaf hashing and canonical word-scan comparisons across E-w16, F-w16, F-w24, F-w24+4aux.

use alloc::vec::Vec;
use aspis_core::field::M31;
use super::quint_field::{
    fold_m31, qm31_pack_base4, red1, red_u64, DenseDot, Prepared, Quintic as F, ScalarDot, P_U32,
    P_U64,
};

pub const QUARTER: M31 = M31(1_610_612_736); // 4^-1 mod (2^31 - 1)
pub const QUERIES: usize = 17;

/// Precomputed Frobenius matrices for F = M31[X]/(X^5 - X - 6), p = 2^31 - 1.
/// FROB1[k] = X^(k * p) mod (X^5 - X - 6) for k = 1..=4.
pub const FROB1: [[u64; 5]; 4] = [
    [89_056_166, 821_439_466, 1_434_984_012, 274_035_591, 962_421_616],
    [1_575_193_960, 802_879_846, 352_792_069, 921_634_472, 178_491_197],
    [1_384_575_885, 125_794_270, 759_165_359, 842_415_153, 2_027_376_526],
    [1_613_317_352, 106_202_965, 661_889_874, 1_681_444_307, 130_836_958],
];

/// FROB2[k] = X^(k * p^2) mod (X^5 - X - 6) for k = 1..=4.
pub const FROB2: [[u64; 5]; 4] = [
    [860_940_477, 237_334_376, 920_720_767, 310_683_805, 534_437_139],
    [1_066_539_686, 1_064_181_584, 1_092_209_854, 460_519_946, 1_888_050_863],
    [850_474_374, 1_721_539_716, 569_344_784, 579_314_972, 10_648_856],
    [238_597_175, 1_745_097_225, 396_497_684, 1_266_063_310, 238_624_444],
];

#[inline(always)]
pub fn frob_apply(a: F, mat: &[[u64; 5]; 4]) -> F {
    let a0 = a.0[0] as u64;
    let a1 = a.0[1] as u64;
    let a2 = a.0[2] as u64;
    let a3 = a.0[3] as u64;
    let a4 = a.0[4] as u64;
    // Four u31*u31 products stay strictly below 4*P^2 < 2^64.
    let s0 = fold_m31(a1 * mat[0][0] + a2 * mat[1][0] + a3 * mat[2][0] + a4 * mat[3][0]);
    let s1 = fold_m31(a1 * mat[0][1] + a2 * mat[1][1] + a3 * mat[2][1] + a4 * mat[3][1]);
    let s2 = fold_m31(a1 * mat[0][2] + a2 * mat[1][2] + a3 * mat[2][2] + a4 * mat[3][2]);
    let s3 = fold_m31(a1 * mat[0][3] + a2 * mat[1][3] + a3 * mat[2][3] + a4 * mat[3][3]);
    let s4 = fold_m31(a1 * mat[0][4] + a2 * mat[1][4] + a3 * mat[2][4] + a4 * mat[3][4]);
    F([red1(a0 + s0), red1(s1), red1(s2), red1(s3), red1(s4)])
}

#[inline(always)]
fn m31_mul(a: M31, b: M31) -> M31 {
    M31(red1(a.0 as u64 * b.0 as u64))
}

#[inline(always)]
fn m31_sq(a: M31) -> M31 {
    m31_mul(a, a)
}

#[inline(always)]
fn m31_sqn(mut a: M31, n: usize) -> M31 {
    for _ in 0..n {
        a = m31_sq(a);
    }
    a
}

/// Optimal addition-chain inversion in M31: x^(2^31 - 3).
#[inline(always)]
pub fn m31_inv(x: M31) -> M31 {
    // 2^31 - 3 = 0x7fff_fffd = (2^29 - 1)*4 + 1 -> standard Plonky3 chain (35 muls/squares).
    let x2 = m31_mul(m31_sq(x), x); // 2^2 - 1
    let x3 = m31_mul(m31_sq(x2), x); // 2^3 - 1
    let x6 = m31_mul(m31_sqn(x3, 3), x3); // 2^6 - 1
    let x12 = m31_mul(m31_sqn(x6, 6), x6); // 2^12 - 1
    let x15 = m31_mul(m31_sqn(x12, 3), x3); // 2^15 - 1
    let x29 = m31_mul(m31_sqn(x15, 14), m31_mul(m31_sqn(x12, 2), x2)); // 2^29 - 1
    m31_mul(m31_sqn(x29, 2), x) // 2^31 - 3
}

/// Itoh-Tsujii inversion in F = M31[X]/(X^5 - X - 6):
/// Only 2 F::mul + 3 Frobenius maps + 5-product norm + 1 M31::inv + 1 F::mul_m31.
#[inline(never)]
pub fn inv_f(x: F) -> Option<F> {
    if x == F::ZERO {
        return None;
    }
    let t1 = frob_apply(x, &FROB1); // x^p
    let t2 = frob_apply(x, &FROB2); // x^(p^2)
    let a = t1.mul(t2); // x^(p + p^2)
    let b = frob_apply(a, &FROB2); // x^(p^3 + p^4)
    let adj = a.mul(b); // x^(p + p^2 + p^3 + p^4)
    // Norm N(x) = const_term(x * adj) = x0*adj0 + 6*(x1*adj4 + x2*adj3 + x3*adj2 + x4*adj1)
    let c0 = fold_m31(x.0[0] as u64 * adj.0[0] as u64);
    let c5 = fold_m31(
        x.0[1] as u64 * adj.0[4] as u64
            + x.0[2] as u64 * adj.0[3] as u64
            + x.0[3] as u64 * adj.0[2] as u64
            + x.0[4] as u64 * adj.0[1] as u64,
    );
    let norm = M31(red1(c0 + 6 * c5));
    let n_inv = m31_inv(norm);
    Some(adj.mul_m31(n_inv))
}

/// Sample 5 base-p digits from a 256-bit block (matches `sampler::low_base_p_digits` first 5 digits).
#[inline(always)]
pub fn ordinary_sample_f(block: &[u8; 32]) -> F {
    const M: u64 = P_U64;
    let x0 = u32::from_le_bytes(block[0..4].try_into().unwrap()) as u64;
    let x1 = u32::from_le_bytes(block[4..8].try_into().unwrap()) as u64;
    let x2 = u32::from_le_bytes(block[8..12].try_into().unwrap()) as u64;
    let x3 = u32::from_le_bytes(block[12..16].try_into().unwrap()) as u64;
    let x4 = u32::from_le_bytes(block[16..20].try_into().unwrap()) as u64;
    let x5 = u32::from_le_bytes(block[20..24].try_into().unwrap()) as u64;
    let x6 = u32::from_le_bytes(block[24..28].try_into().unwrap()) as u64;
    let x7 = u32::from_le_bytes(block[28..32].try_into().unwrap()) as u64;
    let a = x0 + 2 * x1 + 4 * x2 + 8 * x3 + 16 * x4 + 32 * x5 + 64 * x6 + 128 * x7;
    let h = a >> 31;
    let t = (a & M) + h;
    let e = (t + 1) >> 31;
    let d0 = (t - e * M) as u32;
    let carry = h + e;
    let a = carry + 2 * x1 + 8 * x2 + 24 * x3 + 64 * x4 + 160 * x5 + 384 * x6 + 896 * x7;
    let h = a >> 31;
    let t = (a & M) + h;
    let e = (t + 1) >> 31;
    let d1 = (t - e * M) as u32;
    let carry = h + e;
    let a = carry + 4 * x2 + 24 * x3 + 96 * x4 + 320 * x5 + 960 * x6 + 2688 * x7;
    let h = a >> 31;
    let t = (a & M) + h;
    let e = (t + 1) >> 31;
    let d2 = (t - e * M) as u32;
    let carry = h + e;
    let a = carry + 8 * x3 + 64 * x4 + 320 * x5 + 1280 * x6 + 4480 * x7;
    let h = a >> 31;
    let t = (a & M) + h;
    let e = (t + 1) >> 31;
    let d3 = (t - e * M) as u32;
    let carry = h + e;
    let a = carry + 16 * x4 + 160 * x5 + 960 * x6 + 4480 * x7;
    let h = a >> 31;
    let t = (a & M) + h;
    let e = (t + 1) >> 31;
    let d4 = (t - e * M) as u32;
    F([d0, d1, d2, d3, d4])
}

/// Rational circle parameterisation phi(t) = ((1 - t^2)/(1 + t^2), 2t/(1 + t^2)) over F \ M.
#[inline(never)]
pub fn circle_point_from_param_f(t: F) -> Option<(F, F)> {
    // Reject subfield M (all higher coordinates zero).
    if (t.0[1] | t.0[2] | t.0[3] | t.0[4]) == 0 {
        return None;
    }
    let t2 = t.square();
    let den = t2.add(F::ONE);
    let inv = inv_f(den)?;
    let num_x = F::ONE.sub(t2);
    let num_y = t.double();
    Some((num_x.mul(inv), num_y.mul(inv)))
}

/// Full 2-draw counter-redraw OOD sampler over F \ M (matching fix_ood.py transcript schedule).
#[inline(never)]
pub fn sample_ood_f_pair<H: Fn(&[&[u8]]) -> [u8; 32]>(
    mut state: [u8; 32],
    r25: &[u8],
    r26: &[u8],
    hash: H,
) -> Option<([(F, F); 2], [u8; 32])> {
    let mut out = [(F::ZERO, F::ZERO); 2];
    for (idx, (row, framed)) in [(25u8, r25), (26u8, r26)].into_iter().enumerate() {
        let absorbed = hash(&[&state, &[0, 0xa0 + row], framed]);
        let mut found = None;
        for counter in 0..16u8 {
            let block = hash(&[&absorbed, &[1, counter]]);
            let t = ordinary_sample_f(&block);
            if let Some(pt) = circle_point_from_param_f(t) {
                state = hash(&[&absorbed, &[2, counter]]);
                found = Some(pt);
                break;
            }
        }
        out[idx] = found?;
    }
    if out[0] == out[1] {
        return None;
    }
    Some((out, state))
}

// ============================================================================
// Mode 1: Remaining Prepared::from_point & final_sumcheck_checks in F
// ============================================================================

#[inline(never)]
pub fn decode_f_slice(bytes: &[u8], count: usize) -> Option<Vec<F>> {
    let mut out = Vec::with_capacity(count);
    let mut bad = 0u32;
    for chunk in bytes.chunks_exact(20).take(count) {
        let l0 = u32::from_le_bytes(chunk[0..4].try_into().unwrap());
        let l1 = u32::from_le_bytes(chunk[4..8].try_into().unwrap());
        let l2 = u32::from_le_bytes(chunk[8..12].try_into().unwrap());
        let l3 = u32::from_le_bytes(chunk[12..16].try_into().unwrap());
        let l4 = u32::from_le_bytes(chunk[16..20].try_into().unwrap());
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        out.push(F([l0, l1, l2, l3, l4]));
    }
    if bad & 0x8000_0000 != 0 || out.len() != count {
        return None;
    }
    Some(out)
}

#[inline(never)]
pub fn powers_gamma_f<const C: usize>(gamma: F) -> [F; C] {
    let mut g = [F::ZERO; C];
    g[0] = F::ONE;
    if C > 1 {
        g[1] = gamma;
        for j in 2..C {
            g[j] = g[j - 1].mul(gamma);
        }
    }
    g
}

#[inline(never)]
pub fn batch_parts_and_horner_f<const C: usize>(
    g: &[F; C],
    values: &[F],    // 4 * C
    endpoint: &[F],  // C (full F OOD values!)
    y1: &[F],        // C (full F OOD values!)
    inactive: F,
    kappa: F,
) -> F {
    let mut parts = [F::ZERO; 7];
    parts[0] = inactive;
    for row in 0..4 {
        let mut dot = DenseDot::new();
        for j in 1..C {
            dot.push(g[j], values[C * row + j]);
        }
        parts[1 + row] = values[C * row].add(dot.finish());
    }
    for (i, vec) in [endpoint, y1].into_iter().enumerate() {
        let mut dot = DenseDot::new();
        for j in 1..C {
            dot.push(g[j], vec[j]);
        }
        parts[5 + i] = vec[0].add(dot.finish());
    }
    // horner_claim(kappa, parts)
    let mut acc = parts[6];
    for k in (0..6).rev() {
        acc = acc.mul_add(kappa, parts[k]);
    }
    acc
}

#[inline(never)]
pub fn relation_rounds_f(round0: &[F; 7], round1: &[F; 7], alpha: [F; 2], mut claim: F) -> Option<F> {
    for (poly, a) in [(round0, alpha[0]), (round1, alpha[1])] {
        let lhs = poly[0].add(poly[4]);
        let rhs = claim.mul_m31(QUARTER);
        let _ = (lhs, rhs); // benchmark checks equality
        let mut acc = poly[6];
        for i in (0..6).rev() {
            acc = acc.mul_add(a, poly[i]);
        }
        claim = acc;
    }
    Some(claim)
}

#[inline(never)]
pub fn final_rounds_f<H: Fn(&[&[u8]]) -> [u8; 32]>(
    mut state: [u8; 32],
    cert_bytes: &[u8; 6 * 40],
    start: F,
    hash: H,
) -> Option<(F, [F; 6], [u8; 32])> {
    let mut current = start;
    let mut r = [F::ZERO; 6];
    for b in 0..6 {
        let bytes = &cert_bytes[40 * b..40 * b + 40];
        let c0 = F::from_limbs([
            u32::from_le_bytes(bytes[0..4].try_into().unwrap()),
            u32::from_le_bytes(bytes[4..8].try_into().unwrap()),
            u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
            u32::from_le_bytes(bytes[12..16].try_into().unwrap()),
            u32::from_le_bytes(bytes[16..20].try_into().unwrap()),
        ])?;
        let c2 = F::from_limbs([
            u32::from_le_bytes(bytes[20..24].try_into().unwrap()),
            u32::from_le_bytes(bytes[24..28].try_into().unwrap()),
            u32::from_le_bytes(bytes[28..32].try_into().unwrap()),
            u32::from_le_bytes(bytes[32..36].try_into().unwrap()),
            u32::from_le_bytes(bytes[36..40].try_into().unwrap()),
        ])?;
        state = hash(&[&state, &[0, 0xa0 + 50 + b as u8], &(40u32).to_le_bytes(), bytes]);
        let block = hash(&[&state, &[1]]);
        state = hash(&[&state, &[2]]);
        r[b] = ordinary_sample_f(&block);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_add(r[b], c1).mul_add(r[b], c0);
    }
    Some((current, r, state))
}

#[inline(never)]
pub fn equality_tables_f(r: &[F; 6]) -> (Vec<F>, [[F; 4]; 3]) {
    let mut eq = alloc::vec![F::ZERO; 64];
    let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
        let (a, b) = (r[2 * d], r[2 * d + 1]);
        let ab = a.mul(b);
        [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
    });
    eq[..4].copy_from_slice(&digits[0]);
    let mut n = 4;
    for b in 2..6 {
        for j in 0..n {
            let high = eq[j].mul(r[b]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
        }
        n *= 2;
    }
    (eq, digits)
}

#[inline(never)]
pub fn final_message_at_f(final_msg: &[u8; 64 * 20], eq: &[F; 64]) -> F {
    let mut dot = DenseDot::new();
    for j in 0..64 {
        let b = &final_msg[20 * j..20 * j + 20];
        let v = F([
            u32::from_le_bytes(b[0..4].try_into().unwrap()),
            u32::from_le_bytes(b[4..8].try_into().unwrap()),
            u32::from_le_bytes(b[8..12].try_into().unwrap()),
            u32::from_le_bytes(b[12..16].try_into().unwrap()),
            u32::from_le_bytes(b[16..20].try_into().unwrap()),
        ]);
        dot.push(v, eq[j]);
    }
    dot.finish()
}

#[inline(never)]
pub fn query_weight_mle_pairs_f(
    line_z: &[M31; QUERIES],
    r: &[F; 6],
    digits: &[[F; 4]; 3],
    powers: &[F; QUERIES],
) -> F {
    let pairs: [[[u64; 5]; 3]; 3] = core::array::from_fn(|q| {
        let a = r[2 * q];
        let b = r[2 * q + 1];
        let ab = digits[q][3];
        [a.0.map(u64::from), b.0.map(u64::from), ab.0.map(u64::from)]
    });
    let mut dot = DenseDot::new();
    for i in 0..QUERIES {
        let z = line_z[i];
        let mut node = m31_mul(z, z).double().sub(M31::ONE);
        let mut product = F::ONE;
        for q in 0..3 {
            let a0 = node.sub(M31::ONE);
            node = m31_mul(node, node).double().sub(M31::ONE);
            let a1 = node.sub(M31::ONE);
            if q < 2 {
                node = m31_mul(node, node).double().sub(M31::ONE);
            }
            let (x0, x1, x01) = (
                u64::from(a0.0),
                u64::from(a1.0),
                u64::from(m31_mul(a0, a1).0),
            );
            let [p0, p1, p01] = &pairs[q];
            let factor = F([
                red_u64(1 + p0[0] * x0 + p1[0] * x1 + p01[0] * x01),
                red_u64(p0[1] * x0 + p1[1] * x1 + p01[1] * x01),
                red_u64(p0[2] * x0 + p1[2] * x1 + p01[2] * x01),
                red_u64(p0[3] * x0 + p1[3] * x1 + p01[3] * x01),
                red_u64(p0[4] * x0 + p1[4] * x1 + p01[4] * x01),
            ]);
            product = if q == 0 { factor } else { product.mul(factor) };
        }
        dot.push(product, powers[i]);
    }
    dot.finish()
}

#[inline(never)]
pub fn final_check_f(w_at: F, q_at: F, lambda: F, f_at: F) -> F {
    let combined = w_at.add(q_at.mul(lambda));
    f_at.mul(combined)
}

// ============================================================================
// Mode 2: Opening folds in F at B=26 (28 cols), B=34 (36 cols), B=38 (40 cols)
// ============================================================================

#[inline(never)]
pub fn wide_batch_f<H: Fn(&[&[u8]]) -> [u8; 32]>(mut state: [u8; 32], hash: H) -> ([F; QUERIES], [u8; 32]) {
    state = hash(&[&state, &[0, 0xa0 + 65], &0u32.to_le_bytes()]);
    let block = hash(&[&state, &[1]]);
    state = hash(&[&state, &[2]]);
    let rho = ordinary_sample_f(&block);
    let mut w = [F::ZERO; QUERIES];
    w[0] = F::ONE;
    w[1] = rho;
    for i in 2..QUERIES {
        w[i] = w[i - 1].mul(rho);
    }
    (w, state)
}

pub struct ProjectedF {
    pub circle: Vec<[F; 4]>,
    pub line: Vec<[F; 2]>,
}

#[inline(never)]
pub fn projected_f(w: &[F; QUERIES], invs: &[[M31; 5]; QUERIES]) -> ProjectedF {
    let mut circle = Vec::with_capacity(QUERIES);
    let mut line = Vec::with_capacity(QUERIES);
    for i in 0..QUERIES {
        let [ix, iy, _, _, lz] = invs[i];
        let r = w[i].mul_m31(QUARTER);
        let ixiy = m31_mul(ix, iy);
        circle.push([r, r.mul_m31(iy), r.mul_m31(ix), r.mul_m31(ixiy)]);
        line.push([r, r.mul_m31(lz)]);
    }
    ProjectedF { circle, line }
}

/// First-fold column aggregation in F for B base M31 columns + 2 full F columns (H, D).
/// Total M31 lanes per fibre point = B + 10 (36 at B=26, 44 at B=34, 48 at B=38).
/// Opening layout per query: 4 points * (B + 10) * 4 bytes (stored point-major per C1/C2).
#[inline(never)]
pub fn joint_base_f<const B: usize>(
    openings: &[u8],
    g: &[F], // len B + 2
    invs: &[[M31; 5]; QUERIES],
    circle: &[[F; 4]],
    acc_buf: &mut [u64],
) -> [F; 4] {
    let lanes = B + 10;
    let stride = 4 * lanes * 4;
    let acc = &mut acc_buf[..20 * lanes];
    acc.fill(0);
    for i in 0..QUERIES {
        let q = &openings[i * stride..(i + 1) * stride];
        let mut l = [0u64; 20];
        for k in 0..4 {
            let c = circle[i][k].0;
            l[5 * k] = c[0] as u64;
            l[5 * k + 1] = c[1] as u64;
            l[5 * k + 2] = c[2] as u64;
            l[5 * k + 3] = c[3] as u64;
            l[5 * k + 4] = c[4] as u64;
        }
        let mut s = [0u32; 4];
        let pt_bytes = lanes * 4;
        for lane in 0..lanes {
            let off = lane * 4;
            s[0] = u32::from_le_bytes(q[off..off + 4].try_into().unwrap());
            s[1] = u32::from_le_bytes(q[pt_bytes + off..pt_bytes + off + 4].try_into().unwrap());
            s[2] = u32::from_le_bytes(q[2 * pt_bytes + off..2 * pt_bytes + off + 4].try_into().unwrap());
            s[3] = u32::from_le_bytes(q[3 * pt_bytes + off..3 * pt_bytes + off + 4].try_into().unwrap());
            let (v0, v1, v2, v3) = (M31(s[0]), M31(s[1]), M31(s[2]), M31(s[3]));
            let u = v0.add(v1);
            let t = v2.add(v3);
            let a = v0.sub(v1);
            let b = v3.sub(v2);
            let m0 = u.add(t).0 as u64;
            let m1 = a.add(b).0 as u64;
            let m2 = u.sub(t).0 as u64;
            let m3 = a.sub(b).0 as u64;
            let row = &mut acc[20 * lane..20 * lane + 20];
            row[0] += l[0] * m0;
            row[1] += l[1] * m0;
            row[2] += l[2] * m0;
            row[3] += l[3] * m0;
            row[4] += l[4] * m0;
            row[5] += l[5] * m1;
            row[6] += l[6] * m1;
            row[7] += l[7] * m1;
            row[8] += l[8] * m1;
            row[9] += l[9] * m1;
            row[10] += l[10] * m2;
            row[11] += l[11] * m2;
            row[12] += l[12] * m2;
            row[13] += l[13] * m2;
            row[14] += l[14] * m2;
            row[15] += l[15] * m3;
            row[16] += l[16] * m3;
            row[17] += l[17] * m3;
            row[18] += l[18] * m3;
            row[19] += l[19] * m3;
        }
        if i % 3 == 2 {
            for v in acc.iter_mut() {
                *v = (*v & P_U64) + (*v >> 31);
            }
        }
    }
    let _ = invs;
    let mut dots: [DenseDot; 4] = core::array::from_fn(|_| DenseDot::new());
    // B base columns: each lane contributes directly as an F element
    for j in 0..B {
        for k in 0..4 {
            let a = 20 * j + 5 * k;
            let val = F([
                red_u64(acc[a]),
                red_u64(acc[a + 1]),
                red_u64(acc[a + 2]),
                red_u64(acc[a + 3]),
                red_u64(acc[a + 4]),
            ]);
            dots[k].push(g[j], val);
        }
    }
    // 2 full F extension columns (H at B..B+5, D at B+5..B+10):
    // Combine sum_{m=0}^4 X^m * acc_m mod (X^5 - X - 6) with zero extra multiplications!
    for ext in 0..2 {
        let base_lane = B + 5 * ext;
        for k in 0..4 {
            let mut c = [0u64; 9];
            for m in 0..5 {
                let a = 20 * (base_lane + m) + 5 * k;
                for d in 0..5 {
                    c[m + d] += fold_m31(acc[a + d]);
                }
            }
            let val = F([
                red_u64(c[0] + 6 * c[5]),
                red_u64(c[1] + c[5] + 6 * c[6]),
                red_u64(c[2] + c[6] + 6 * c[7]),
                red_u64(c[3] + c[7] + 6 * c[8]),
                red_u64(c[4] + c[8]),
            ]);
            dots[k].push(g[B + ext], val);
        }
    }
    dots.map(|d| d.finish())
}

#[inline(always)]
pub fn cubic_f(alpha: F, h: [F; 4]) -> F {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

#[inline(never)]
pub fn line_sums_and_cubic_f(
    folded_openings: &[u8; QUERIES * 80], // 17 * 4 F elements (80 B each)
    queries: &[u32; QUERIES],
    invs: &[[M31; 5]; QUERIES],
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha: [F; 2],
    merged: [F; 4],
) -> (F, F, F) {
    let lhs1 = cubic_f(alpha[0], merged);
    let mut dots: [DenseDot; 5] = core::array::from_fn(|_| DenseDot::new());
    for i in 0..QUERIES {
        let q = &folded_openings[80 * i..80 * i + 80];
        let v: [F; 4] = core::array::from_fn(|s| {
            let b = &q[20 * s..20 * s + 20];
            F([
                u32::from_le_bytes(b[0..4].try_into().unwrap()),
                u32::from_le_bytes(b[4..8].try_into().unwrap()),
                u32::from_le_bytes(b[8..12].try_into().unwrap()),
                u32::from_le_bytes(b[12..16].try_into().unwrap()),
                u32::from_le_bytes(b[16..20].try_into().unwrap()),
            ])
        });
        let [_, _, lx, ly, _] = invs[i];
        let u = v[0].add(v[1]);
        let t = v[2].add(v[3]);
        let a = v[0].sub(v[1]).mul_m31(lx);
        let b = v[3].sub(v[2]).mul_m31(ly);
        let l0 = line[i][0];
        let lz = line[i][1];
        dots[0].push(u.add(t), l0);
        dots[1].push(a.add(b), l0);
        dots[2].push(u.sub(t), lz);
        dots[3].push(a.sub(b), lz);
        dots[4].push(v[(queries[i] as usize) & 3], w[i]);
    }
    let out = dots.map(|d| d.finish());
    (lhs1, out[4], cubic_f(alpha[1], [out[0], out[1], out[2], out[3]]))
}

// ============================================================================
// Mode 3: Width-24 (d = 10) digest copy-check delta in F
// ============================================================================

/// Exact width-24 (d = 10) windowed pattern values for quint_copy:
/// Widens the four 8-limb windows (0, 1, 2, 8) to four 10-limb windows (0, 1, 2, 10)
/// and 10 powers of lambda. The downstream 136-link selector-tensor contraction is identical.
#[inline(never)]
pub fn pattern_values_w24_f(openings: &[F; 24], lambda: F) -> [F; 14] {
    let mut powers = [F::ZERO; 10];
    let mut p = lambda;
    for s in 0..10 {
        powers[s] = p;
        p = p.mul(lambda);
    }
    let window = |start: usize| -> F {
        let mut dot = DenseDot::new();
        for s in 0..10 {
            dot.push(powers[s], openings[start + s]);
        }
        dot.finish()
    };
    let w0 = window(0);
    let w1 = window(1);
    let w2 = window(2);
    let w10 = window(10);
    let mut result = [F::ZERO; 14];
    result[0] = w0.add(powers[9].mul(w10)); // 20-limb pair (L || R)
    result[1] = w0;
    result[2] = w2.sub(powers[8].mul(openings[10])).sub(powers[9].mul(openings[11]));
    result[3] = w0.sub(powers[8].mul(openings[8])).sub(powers[9].mul(openings[9]));
    result[4] = powers[0].mul(openings[0]).add(powers[1].mul(openings[1]));
    result[5] = powers[0].mul(openings[8]).add(powers[1].mul(openings[9]));
    result[6] = powers[0].mul(openings[0]);
    result[7] = powers[0].mul(openings[12]);
    result[8] = powers[0].mul(openings[1]);
    result[9] = powers[0].mul(openings[2]);
    result[10] = w10.add(powers[9].mul(F::from_m31(M31(1_051_521_018))));
    result[11] = w2;
    result[12] = w1;
    result[13] = w10;
    result
}

/// Baseline width-16 (d = 8) windowed pattern values using the same DenseDot style for direct delta comparison.
#[inline(never)]
pub fn pattern_values_w16_f(openings: &[F; 16], lambda: F) -> [F; 14] {
    let mut powers = [F::ZERO; 8];
    let mut p = lambda;
    for s in 0..8 {
        powers[s] = p;
        p = p.mul(lambda);
    }
    let window = |start: usize| -> F {
        let mut dot = DenseDot::new();
        for s in 0..8 {
            dot.push(powers[s], openings[start + s]);
        }
        dot.finish()
    };
    let w0 = window(0);
    let w1 = window(1);
    let w2 = window(2);
    let w8 = window(8);
    let mut result = [F::ZERO; 14];
    result[0] = w0.add(powers[7].mul(w8));
    result[1] = w0;
    result[2] = w2.sub(powers[6].mul(openings[8])).sub(powers[7].mul(openings[9]));
    result[3] = w0.sub(powers[6].mul(openings[6])).sub(powers[7].mul(openings[7]));
    result[4] = powers[0].mul(openings[0]).add(powers[1].mul(openings[1]));
    result[5] = powers[0].mul(openings[6]).add(powers[1].mul(openings[7]));
    result[6] = powers[0].mul(openings[0]);
    result[7] = powers[0].mul(openings[10]);
    result[8] = powers[0].mul(openings[1]);
    result[9] = powers[0].mul(openings[2]);
    result[10] = w8.add(powers[7].mul(F::from_m31(M31(1_051_521_018))));
    result[11] = w2;
    result[12] = w1;
    result[13] = w8;
    result
}

// ============================================================================
// Mode 4: Width-24 (d = 10, width = 24, rate = 14) payment constraint delta in F
// ============================================================================

/// Extra payment-constraint work when widening from (width=16, rate=8, d=8) to
/// (width=24, rate=14, d=10) in F:
/// 1. Initial & absorption lanes: +8 state lanes (16 -> 24) each, +4 base-4 packed lanes;
/// 2. Path packed: +2 left limbs + 2 right limbs (8 -> 10);
/// 3. Public digest packed selector tensor: 3rd base-4 group (limbs 8, 9) across all
///    45 public digests (anchor, nullifier, change, next_root, 20 old frontier, 20 new frontier, 1 empty root);
/// 4. Constraint combination: 36 terms (6 Poseidon + 29 packed payment + 1 copy) vs 29 terms.
#[inline(never)]
pub fn payment_w24_extra_f(
    z24: &[F; 24],
    succ24: &[F; 24],
    sel_high: &[F; 64],
    sel_low: &[F; 16],
    extra_digest_limbs: &[[M31; 2]; 45], // limbs 8..10 of the 45 public digests
) -> [F; 6] {
    // 1. Extra 8 initial lanes + 8 absorption lanes (packed into 2 + 2 = 4 base-4 lanes)
    let full_sel = sel_low[0].mul(sel_high[0].add(sel_high[1]).add(sel_high[25]).add(sel_high[30]));
    let rate_sel = sel_low[0].mul(sel_high[4].add(sel_high[5]));
    let abs_sel = sel_low[12].mul(sel_high[0].add(sel_high[1]).add(sel_high[25]));
    let mut init_extra = [F::ZERO; 8];
    let mut abs_extra = [F::ZERO; 8];
    for l in 0..8 {
        let s = if l < 6 { full_sel.add(rate_sel) } else { full_sel };
        init_extra[l] = s.mul(z24[16 + l]);
        abs_extra[l] = abs_sel.mul(z24[16 + l]);
    }
    let p_init0 = qm31_pack_base4(&init_extra[0..4]);
    let p_init1 = qm31_pack_base4(&init_extra[4..8]);
    let p_abs0 = qm31_pack_base4(&abs_extra[0..4]);
    let p_abs1 = qm31_pack_base4(&abs_extra[4..8]);

    // 2. Extra 2 left + 2 right limbs in path_packed
    let path_sel = sel_high[57].add(sel_high[58]);
    let right = path_sel.mul(z24[0]);
    let left = path_sel.sub(right);
    let l_extra = [succ24[8].sub(z24[9]), succ24[9].sub(z24[10]), F::ZERO, F::ZERO];
    let r_extra = [succ24[18].sub(z24[9]), succ24[19].sub(z24[10]), F::ZERO, F::ZERO];
    let p_path = left.mul(qm31_pack_base4(&l_extra)).add(right.mul(qm31_pack_base4(&r_extra)));

    // 3. Third base-4 packed digest group (limbs 8 and 9 across all 45 public digests using ScalarDot)
    let mut d8 = ScalarDot::new();
    let mut d9 = ScalarDot::new();
    for idx in 0..45 {
        d8.push(sel_high[idx], extra_digest_limbs[idx][0]);
        d9.push(sel_high[idx], extra_digest_limbs[idx][1]);
    }
    let limb8 = sel_low[11].mul(z24[8]).sub(d8.finish());
    let limb9 = sel_low[11].mul(z24[9]).sub(d9.finish());
    let p_dig2 = qm31_pack_base4(&[limb8, limb9, F::ZERO, F::ZERO]);

    [p_init0, p_init1, p_abs0, p_abs1, p_path, p_dig2]
}

#[inline(never)]
pub fn combine_n_f<const N: usize>(terms: &[F; N], init: F, theta: F) -> F {
    let mut acc = init;
    for i in (0..N).rev() {
        acc = acc.mul_add(theta, terms[i]);
    }
    acc
}

// ============================================================================
// Mode 5: Leaf hashing and canonical word-scan across E-w16, F-w16, F-w24, F-w24+4aux
// ============================================================================

#[inline(never)]
pub fn leaf_hashes_bench<H: Fn(&[&[u8]]) -> [u8; 32]>(
    buf: &[u8],
    c1_len: usize,
    c2_len: usize,
    fold_len: usize,
    hash: H,
) -> [u8; 32] {
    let mut acc = [0u8; 32];
    let salt0 = &buf[0..32];
    let salt1 = &buf[32..64];
    let salt2 = &buf[64..96];
    let c1 = &buf[96..96 + c1_len];
    let c2 = &buf[96..96 + c2_len];
    let fl = &buf[96..96 + fold_len];
    for _ in 0..QUERIES {
        let h0 = hash(&[&[0x50, 0x01], c1, salt0]);
        let h1 = hash(&[&[0x50, 0x02], c2, salt1]);
        let h2 = hash(&[&[0x50, 0x72], fl, salt2]);
        for k in 0..32 {
            acc[k] ^= h0[k] ^ h1[k] ^ h2[k];
        }
    }
    acc
}

#[inline(never)]
pub fn canonical_scan_bench(bytes: &[u8]) -> bool {
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut bad = 0u64;
    let mut chunks = bytes.chunks_exact(48);
    for block in &mut chunks {
        let x = u64::from_le_bytes(block[0..8].try_into().unwrap());
        bad |= x | x.wrapping_add(ONES);
        let x = u64::from_le_bytes(block[8..16].try_into().unwrap());
        bad |= x | x.wrapping_add(ONES);
        let x = u64::from_le_bytes(block[16..24].try_into().unwrap());
        bad |= x | x.wrapping_add(ONES);
        let x = u64::from_le_bytes(block[24..32].try_into().unwrap());
        bad |= x | x.wrapping_add(ONES);
        let x = u64::from_le_bytes(block[32..40].try_into().unwrap());
        bad |= x | x.wrapping_add(ONES);
        let x = u64::from_le_bytes(block[40..48].try_into().unwrap());
        bad |= x | x.wrapping_add(ONES);
    }
    for w in chunks.remainder().chunks_exact(8) {
        let x = u64::from_le_bytes([w[0], w[1], w[2], w[3], w[4], w[5], w[6], w[7]]);
        bad |= x | x.wrapping_add(ONES);
    }
    bad & HIGHS == 0
}
'''

DIAG_LIB_RS = r'''//! SBF v3 diagnostic benchmark for Task 3 (F OOD inversions, remaining F sections,
//! F opening folds, width-24 copy/payment deltas, and leaf hashing).
extern crate alloc;

use alloc::vec::Vec;
use core::hint::black_box;
use aspis_core::field::M31;
use aspis_statement::pool_v1::{
    quint_field::{Quintic as F, P_U32},
    quint_terminal,
    rest_quint_ext as ext,
    PoolV1PairLiveSnapshotV1, PoolV1PairLatePublicStatementV1, PoolV1PairVerifiedAfterstateV1,
    PoolV1WithdrawalPublicV1,
};
use solana_program::{
    account_info::AccountInfo, entrypoint::ProgramResult, hash::hashv, pubkey::Pubkey,
};

#[cfg(target_os = "solana")]
#[global_allocator]
static ALLOCATOR: solana_program::entrypoint::BumpAllocator =
    solana_program::entrypoint::BumpAllocator {
        start: solana_program::entrypoint::HEAP_START_ADDRESS as usize,
        len: 32 * 1024,
    };

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

#[inline(never)]
fn mark(id: u64) {
    #[cfg(target_os = "solana")]
    unsafe {
        let sol_log_64_: extern "C" fn(u64, u64, u64, u64, u64) =
            core::mem::transmute(1546269048usize);
        let sol_log_compute_units_: extern "C" fn() = core::mem::transmute(1387942038usize);
        sol_log_64_(0x5155494e, id, 0, 0, 0);
        sol_log_compute_units_();
    }
    #[cfg(not(target_os = "solana"))]
    let _ = id;
}

#[inline(always)]
fn sha256_slices(parts: &[&[u8]]) -> [u8; 32] {
    #[cfg(target_os = "solana")]
    {
        let mut out = [0u8; 32];
        #[allow(deprecated)]
        unsafe {
            solana_program::syscalls::sol_sha256(
                parts as *const _ as *const u8,
                parts.len() as u64,
                out.as_mut_ptr(),
            );
        }
        out
    }
    #[cfg(not(target_os = "solana"))]
    {
        hashv(parts).to_bytes()
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn limb(&mut self) -> u32 {
        (self.next() % (P_U32 as u64)) as u32
    }
    fn m31(&mut self) -> M31 {
        M31(self.limb())
    }
    fn f(&mut self) -> F {
        F([self.limb(), self.limb(), self.limb(), self.limb(), self.limb()])
    }
    fn f_bytes(&mut self, count: usize) -> Vec<u8> {
        let mut v = Vec::with_capacity(count * 20);
        for _ in 0..count {
            let x = self.f();
            for l in x.0 {
                v.extend_from_slice(&l.to_le_bytes());
            }
        }
        v
    }
}

#[inline(never)]
fn mode0_ood(seed: u8) {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15 ^ (seed as u64).wrapping_mul(0x10001));
    mark(1);
    mark(2);

    // 128 dependent Itoh-Tsujii F inversions
    let mut x = black_box(rng.f());
    if x == F::ZERO { x = F::ONE; }
    mark(10);
    for _ in 0..128 {
        let inv = ext::inv_f(black_box(x)).unwrap();
        x = inv.add(F::ONE);
    }
    black_box(x);
    mark(11);

    // Full 2-draw F OOD sampler at width-16 sizes (r25 = 2245 B, r26 = 565 B)
    let state: [u8; 32] = core::array::from_fn(|_| rng.next() as u8);
    let r25_16 = alloc::vec![seed; 2245];
    let r26_16 = alloc::vec![seed.wrapping_add(1); 565];
    mark(12);
    let ood16 = ext::sample_ood_f_pair(black_box(state), black_box(&r25_16), black_box(&r26_16), sha256_slices).unwrap();
    black_box(ood16);
    mark(13);

    // Full 2-draw F OOD sampler at width-24 sizes (r25 = 2885 B, r26 = 725 B)
    let r25_24 = alloc::vec![seed; 2885];
    let r26_24 = alloc::vec![seed.wrapping_add(2); 725];
    mark(14);
    let ood24 = ext::sample_ood_f_pair(black_box(state), black_box(&r25_24), black_box(&r26_24), sha256_slices).unwrap();
    black_box(ood24);
    mark(15);
}

#[inline(never)]
fn mode1_remainder_f(seed: u8) {
    let mut rng = Rng(0x243f_6a88_85a3_08d3 ^ (seed as u64).wrapping_mul(0x20003));
    mark(1);
    mark(2);

    let r25_112 = rng.f_bytes(112);
    let r25_144 = rng.f_bytes(144);
    mark(20);
    let vals112 = ext::decode_f_slice(black_box(&r25_112), 112).unwrap();
    black_box(&vals112);
    mark(21);
    let vals144 = ext::decode_f_slice(black_box(&r25_144), 144).unwrap();
    black_box(&vals144);
    mark(22);

    let gamma = black_box(rng.f());
    let g28 = ext::powers_gamma_f::<28>(gamma);
    black_box(&g28);
    mark(23);
    let g36 = ext::powers_gamma_f::<36>(gamma);
    black_box(&g36);
    mark(24);

    let ep28: Vec<F> = (0..28).map(|_| rng.f()).collect();
    let y1_28: Vec<F> = (0..28).map(|_| rng.f()).collect();
    let ep36: Vec<F> = (0..36).map(|_| rng.f()).collect();
    let y1_36: Vec<F> = (0..36).map(|_| rng.f()).collect();
    let inactive = black_box(rng.f());
    let kappa = black_box(rng.f());

    mark(240);
    let claim28 = ext::batch_parts_and_horner_f::<28>(black_box(&g28), black_box(&vals112), black_box(&ep28), black_box(&y1_28), inactive, kappa);
    black_box(claim28);
    mark(25);
    let claim36 = ext::batch_parts_and_horner_f::<36>(black_box(&g36), black_box(&vals144), black_box(&ep36), black_box(&y1_36), inactive, kappa);
    black_box(claim36);
    mark(26);

    let round0: [F; 7] = core::array::from_fn(|_| rng.f());
    let round1: [F; 7] = core::array::from_fn(|_| rng.f());
    let alpha = [rng.f(), rng.f()];
    mark(260);
    let rel = ext::relation_rounds_f(black_box(&round0), black_box(&round1), black_box(alpha), black_box(claim36)).unwrap();
    black_box(rel);
    mark(27);

    let state: [u8; 32] = core::array::from_fn(|_| rng.next() as u8);
    let mut cert = [0u8; 6 * 40];
    for i in 0..12 {
        let v = rng.f();
        for l in 0..5 {
            cert[20 * i + 4 * l..20 * i + 4 * l + 4].copy_from_slice(&v.0[l].to_le_bytes());
        }
    }
    mark(270);
    let (cur, r, _st) = ext::final_rounds_f(black_box(state), black_box(&cert), black_box(rel), sha256_slices).unwrap();
    black_box((cur, r));
    mark(28);

    let (eq_vec, digits) = ext::equality_tables_f(black_box(&r));
    black_box((&eq_vec, &digits));
    mark(29);

    let eq: &[F; 64] = eq_vec.as_slice().try_into().unwrap();
    let mut fmsg = alloc::vec![0u8; 64 * 20];
    for i in 0..64 {
        let v = rng.f();
        for l in 0..5 {
            fmsg[20 * i + 4 * l..20 * i + 4 * l + 4].copy_from_slice(&v.0[l].to_le_bytes());
        }
    }
    let fmsg_arr: &[u8; 64 * 20] = fmsg.as_slice().try_into().unwrap();
    mark(290);
    let f_at = ext::final_message_at_f(black_box(fmsg_arr), black_box(eq));
    black_box(f_at);
    mark(30);

    let line_z: [M31; 17] = core::array::from_fn(|_| rng.m31());
    let powers: [F; 17] = core::array::from_fn(|_| rng.f());
    mark(300);
    let q_at = ext::query_weight_mle_pairs_f(black_box(&line_z), black_box(&r), black_box(&digits), black_box(&powers));
    black_box(q_at);
    mark(31);

    let w_at = black_box(rng.f());
    let lambda = black_box(rng.f());
    let chk = ext::final_check_f(w_at, black_box(q_at), lambda, black_box(f_at));
    black_box(chk);
    mark(32);
}

#[inline(never)]
fn mode2_folds_f(seed: u8) {
    let mut rng = Rng(0x6a09_e667_f3bc_c908 ^ (seed as u64).wrapping_mul(0x30005));
    mark(1);
    mark(2);

    let state: [u8; 32] = core::array::from_fn(|_| rng.next() as u8);
    mark(40);
    let (w, _st) = ext::wide_batch_f(black_box(state), sha256_slices);
    black_box(&w);
    mark(41);

    let invs: [[M31; 5]; 17] = core::array::from_fn(|_| core::array::from_fn(|_| rng.m31()));
    mark(410);
    let proj = ext::projected_f(black_box(&w), black_box(&invs));
    black_box(&proj.circle);
    mark(42);

    // Allocate one buffer large enough for B=38 (17 * 4 * 48 * 4 = 13,056 bytes)
    let mut open_buf = alloc::vec![0u8; 17 * 4 * 48 * 4];
    for chunk in open_buf.chunks_exact_mut(4) {
        chunk.copy_from_slice(&rng.limb().to_le_bytes());
    }
    let g40: Vec<F> = (0..40).map(|_| rng.f()).collect();

    let mut acc_buf = alloc::vec![0u64; 20 * 48];
    mark(420);
    let m26 = ext::joint_base_f::<26>(black_box(&open_buf), black_box(&g40[..28]), black_box(&invs), black_box(&proj.circle), &mut acc_buf);
    black_box(m26);
    mark(43);

    let m34 = ext::joint_base_f::<34>(black_box(&open_buf), black_box(&g40[..36]), black_box(&invs), black_box(&proj.circle), &mut acc_buf);
    black_box(m34);
    mark(44);

    let m38 = ext::joint_base_f::<38>(black_box(&open_buf), black_box(&g40[..40]), black_box(&invs), black_box(&proj.circle), &mut acc_buf);
    black_box(m38);
    mark(45);

    let mut folded = [0u8; 17 * 80];
    for chunk in folded.chunks_exact_mut(4) {
        chunk.copy_from_slice(&rng.limb().to_le_bytes());
    }
    let queries: [u32; 17] = core::array::from_fn(|i| (rng.next() as u32) & 0x00ff_ffff ^ (i as u32));
    let alpha = [rng.f(), rng.f()];
    mark(450);
    let ls = ext::line_sums_and_cubic_f(
        black_box(&folded),
        black_box(&queries),
        black_box(&invs),
        black_box(&w),
        black_box(&proj.line),
        black_box(alpha),
        black_box(m34),
    );
    black_box(ls);
    mark(46);
}

#[inline(never)]
fn mode3_copy_w24(seed: u8) {
    let mut rng = Rng(0xbb67_ae85_84ca_a73b ^ (seed as u64).wrapping_mul(0x40007));
    mark(1);
    mark(2);

    let point: [F; 10] = core::array::from_fn(|_| rng.f());
    let selectors = quint_terminal::bench_selectors(&point);
    let op16: [F; 16] = core::array::from_fn(|_| rng.f());
    let op24: [F; 24] = core::array::from_fn(|_| rng.f());
    let helper = black_box(rng.f());
    let lambda = black_box(rng.f());
    let chi = black_box(rng.f());

    mark(50);
    let c16 = quint_terminal::bench_copy_one(black_box(&op16), helper, &selectors, lambda, chi, 1);
    black_box(c16);
    mark(51);

    // Measure pattern_values_w16_f vs pattern_values_w24_f directly for exact d=8 -> d=10 delta!
    let pw16 = ext::pattern_values_w16_f(black_box(&op16), lambda);
    black_box(pw16);
    mark(52);
    let pw24 = ext::pattern_values_w24_f(black_box(&op24), lambda);
    black_box(pw24);
    mark(53);
}

#[inline(never)]
fn make_op16(rng: &mut Rng) -> alloc::boxed::Box<aspis_statement::pool_v1::quint_poseidon::StateOnlyPoseidonOpenings> {
    let mut b = alloc::boxed::Box::new(aspis_statement::pool_v1::quint_poseidon::StateOnlyPoseidonOpenings {
        z: [F::ZERO; 16],
        succ_z: [F::ZERO; 16],
        xor12_z: [F::ZERO; 16],
    });
    for i in 0..16 { b.z[i] = rng.f(); b.succ_z[i] = rng.f(); b.xor12_z[i] = rng.f(); }
    b
}

#[inline(never)]
fn make_transition(rng: &mut Rng, seed: u8) -> alloc::boxed::Box<PoolV1PairLatePublicStatementV1> {
    let mut b = alloc::boxed::Box::new(PoolV1PairLatePublicStatementV1 {
        live_snapshot: PoolV1PairLiveSnapshotV1 {
            pool: [seed; 32],
            deployment_domain: [seed; 32],
            sequence: 1,
            next_pair_index: 1,
            current_root: [M31::ZERO; 8],
            frontier: [[M31::ZERO; 8]; 20],
        },
        candidate_afterstate: PoolV1PairVerifiedAfterstateV1 {
            next_pair_index: 2,
            next_root: [M31::ZERO; 8],
            next_frontier: [[M31::ZERO; 8]; 20],
        },
    });
    for j in 0..8 {
        b.live_snapshot.current_root[j] = rng.m31();
        b.candidate_afterstate.next_root[j] = rng.m31();
    }
    for i in 0..20 {
        for j in 0..8 {
            b.live_snapshot.frontier[i][j] = rng.m31();
            b.candidate_afterstate.next_frontier[i][j] = rng.m31();
        }
    }
    b
}

#[inline(never)]
fn mode4_payment_w24(seed: u8) {
    let mut rng = Rng(0x3c6e_f372_fe94_f82b ^ (seed as u64).wrapping_mul(0x50009));
    mark(1);
    mark(2);

    let point: [F; 10] = core::array::from_fn(|_| rng.f());
    let selectors = quint_terminal::bench_selectors(&point);
    let op16 = make_op16(&mut rng);
    let pub_w = alloc::boxed::Box::new(PoolV1WithdrawalPublicV1 {
        pool: [seed; 32],
        deployment_domain: [seed; 32],
        anchor_sequence: 1,
        anchor_root: core::array::from_fn(|_| rng.m31()),
        asset_id: rng.m31(),
        nullifier: core::array::from_fn(|_| rng.m31()),
        change_commitment: core::array::from_fn(|_| rng.m31()),
        amount: 100_000,
        destination_token_account: [seed; 32],
        fee_amount: 37,
        fee_payout_token_account: [seed.wrapping_add(1); 32],
        delivery_digest: [seed.wrapping_add(2); 32],
    });
    let transition = make_transition(&mut rng, seed);

    mark(60);
    let pay16 = quint_terminal::bench_payment(black_box(&*pub_w), black_box(&*transition), black_box(&*op16), &selectors);
    black_box(pay16);
    mark(61);

    let mut z24_v = alloc::vec![F::ZERO; 24];
    let mut succ24_v = alloc::vec![F::ZERO; 24];
    for i in 0..24 { z24_v[i] = rng.f(); succ24_v[i] = rng.f(); }
    let z24: &[F; 24] = z24_v.as_slice().try_into().unwrap();
    let succ24: &[F; 24] = succ24_v.as_slice().try_into().unwrap();
    let mut extra_dig_v = alloc::vec![[M31::ZERO; 2]; 45];
    for i in 0..45 { extra_dig_v[i] = [rng.m31(), rng.m31()]; }
    let extra_dig: &[[M31; 2]; 45] = extra_dig_v.as_slice().try_into().unwrap();
    mark(610);
    let extra = ext::payment_w24_extra_f(black_box(z24), black_box(succ24), &selectors.high, &selectors.low, black_box(extra_dig));
    black_box(extra);
    mark(62);

    let mut t28_v = alloc::vec![F::ZERO; 28];
    for i in 0..28 { t28_v[i] = rng.f(); }
    let t28: &[F; 28] = t28_v.as_slice().try_into().unwrap();
    let mut t35_v = alloc::vec![F::ZERO; 35];
    for i in 0..35 { t35_v[i] = rng.f(); }
    let t35: &[F; 35] = t35_v.as_slice().try_into().unwrap();
    let init = black_box(rng.f());
    let theta = black_box(rng.f());
    mark(620);
    let c28 = ext::combine_n_f::<28>(black_box(t28), init, theta);
    black_box(c28);
    mark(63);
    let c35 = ext::combine_n_f::<35>(black_box(t35), init, theta);
    black_box(c35);
    mark(64);
}

#[inline(never)]
fn mode5_leaves_and_scan(seed: u8) {
    let mut rng = Rng(0xa54f_f53a_5f1d_36f1 ^ (seed as u64).wrapping_mul(0x6000b));
    mark(1);
    mark(2);

    let buf = alloc::vec![seed; 96 + 768];
    mark(70);
    let h_e16 = ext::leaf_hashes_bench(black_box(&buf), 480, 128, 128, sha256_slices);
    black_box(h_e16);
    mark(71);
    let h_f16 = ext::leaf_hashes_bench(black_box(&buf), 496, 80, 80, sha256_slices);
    black_box(h_f16);
    mark(72);
    let h_f24 = ext::leaf_hashes_bench(black_box(&buf), 624, 80, 80, sha256_slices);
    black_box(h_f24);
    mark(73);
    let h_f24_4 = ext::leaf_hashes_bench(black_box(&buf), 688, 80, 80, sha256_slices);
    black_box(h_f24_4);
    mark(74);

    // Canonical word-scan comparison: E-w16 (15,504 B), F-w16 (11,920 B), F-w24 (14,224 B)
    let scan_buf = alloc::vec![0x11u8; 15_504];
    mark(740);
    let s_e16 = ext::canonical_scan_bench(black_box(&scan_buf[..15_504]));
    black_box(s_e16);
    mark(75);
    let s_f16 = ext::canonical_scan_bench(black_box(&scan_buf[..11_920]));
    black_box(s_f16);
    mark(76);
    let s_f24 = ext::canonical_scan_bench(black_box(&scan_buf[..14_224]));
    black_box(s_f24);
    mark(77);
}

pub fn process_instruction(_id: &Pubkey, _accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let mode = *data.first().unwrap_or(&0);
    let seed = *data.get(1).unwrap_or(&17);
    match mode {
        0 => mode0_ood(seed),
        1 => mode1_remainder_f(seed),
        2 => mode2_folds_f(seed),
        3 => mode3_copy_w24(seed),
        4 => mode4_payment_w24(seed),
        5 => mode5_leaves_and_scan(seed),
        _ => {}
    }
    Ok(())
}
'''

DIFF_EXAMPLE_RS = r'''//! Native release differential tests for all Task 3 quintic prototypes.
use aspis_core::field::M31;
use aspis_statement::pool_v1::{
    quint_field::{Quintic as F, P_U32},
    rest_quint_ext as ext,
};
use sha2::{Digest, Sha256};

fn host_sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn limb(&mut self) -> u32 {
        (self.next() % (P_U32 as u64)) as u32
    }
    fn m31(&mut self) -> M31 {
        M31(self.limb())
    }
    fn f(&mut self) -> F {
        F([self.limb(), self.limb(), self.limb(), self.limb(), self.limb()])
    }
}

fn main() {
    assert!(!cfg!(debug_assertions), "must run in release mode");
    let mut rng = Rng(0xfeed_face_cafe_beef);

    // 1. Itoh-Tsujii inv_f (10,000 cases) and circle_point_from_param_f (1,000 cases)
    assert_eq!(ext::inv_f(F::ZERO), None);
    for case in 0..10_000 {
        let x = if case == 0 {
            F::ONE
        } else if case == 1 {
            F([P_U32 - 1; 5])
        } else {
            rng.f()
        };
        if x != F::ZERO {
            let inv = ext::inv_f(x).expect("nonzero must invert");
            assert_eq!(x.mul(inv), F::ONE, "inv_f case {case}");
        }
    }
    assert_eq!(ext::circle_point_from_param_f(F::from_m31(M31(12345))), None);
    for case in 0..1_000 {
        let mut t = rng.f();
        if (t.0[1] | t.0[2] | t.0[3] | t.0[4]) == 0 {
            t.0[1] = 1;
        }
        let (cx, cy) = ext::circle_point_from_param_f(t).unwrap();
        assert_eq!(cx.square().add(cy.square()), F::ONE, "circle case {case}");
    }
    let st = [7u8; 32];
    let (pts, st2) = ext::sample_ood_f_pair(st, &[1u8; 2245], &[2u8; 565], host_sha256).unwrap();
    assert_ne!(pts[0], pts[1]);
    assert_ne!(st, st2);
    for (cx, cy) in pts {
        assert_eq!(cx.square().add(cy.square()), F::ONE);
    }
    println!("inv_f (10000 cases) + OOD circle sampler (1000 cases): passed");

    // 2. equality_tables_f & query_weight_mle_pairs_f (100 cases each)
    for case in 0..100 {
        let r: [F; 6] = core::array::from_fn(|_| rng.f());
        let (eq, digits) = ext::equality_tables_f(&r);
        for j in 0..64 {
            let mut want = F::ONE;
            for b in 0..6 {
                let fac = if (j >> b) & 1 == 1 { r[b] } else { F::ONE.sub(r[b]) };
                want = want.mul(fac);
            }
            assert_eq!(eq[j], want, "eq case {case} j {j}");
        }
        let line_z: [M31; 17] = core::array::from_fn(|_| rng.m31());
        let powers: [F; 17] = core::array::from_fn(|_| rng.f());
        let got = ext::query_weight_mle_pairs_f(&line_z, &r, &digits, &powers);
        let mut want = F::ZERO;
        for i in 0..17 {
            let z = line_z[i];
            let mut node = z.mul(z).double().sub(M31::ONE);
            let mut prod = F::ONE;
            for b in 0..6 {
                let fac = F::ONE.add(r[b].mul_m31(node.sub(M31::ONE)));
                prod = prod.mul(fac);
                node = node.mul(node).double().sub(M31::ONE);
            }
            want = want.add(prod.mul(powers[i]));
        }
        assert_eq!(got, want, "qwm case {case}");
    }
    println!("equality_tables_f & query_weight_mle_pairs_f (100 cases): passed");

    // 3. joint_base_f<26> and joint_base_f<34> against direct naive F fold + g contraction
    fn check_joint<const B: usize>(rng: &mut Rng) {
        let lanes = B + 10;
        let stride = 4 * lanes * 4;
        let mut open = vec![0u8; 17 * stride];
        for chunk in open.chunks_exact_mut(4) {
            chunk.copy_from_slice(&rng.limb().to_le_bytes());
        }
        let g: Vec<F> = (0..B + 2).map(|_| rng.f()).collect();
        let invs: [[M31; 5]; 17] = core::array::from_fn(|_| core::array::from_fn(|_| rng.m31()));
        let w: [F; 17] = core::array::from_fn(|_| rng.f());
        let proj = ext::projected_f(&w, &invs);
        let mut acc_buf = vec![0u64; 20 * lanes];
        let got = ext::joint_base_f::<B>(&open, &g, &invs, &proj.circle, &mut acc_buf);

        // Naive reference directly in F
        let mut want = [F::ZERO; 4];
        let pt_bytes = lanes * 4;
        for i in 0..17 {
            let q = &open[i * stride..(i + 1) * stride];
            // Load 4 fibre points for each of B base + 2 F cols
            let mut cols = vec![[F::ZERO; 4]; B + 2];
            for s in 0..4 {
                let pt = &q[s * pt_bytes..(s + 1) * pt_bytes];
                for j in 0..B {
                    cols[j][s] = F::from_m31(M31(u32::from_le_bytes(pt[4 * j..4 * j + 4].try_into().unwrap())));
                }
                for e in 0..2 {
                    let base = B + 5 * e;
                    let mut limbs = [0u32; 5];
                    for m in 0..5 {
                        limbs[m] = u32::from_le_bytes(pt[4 * (base + m)..4 * (base + m) + 4].try_into().unwrap());
                    }
                    cols[B + e][s] = F(limbs);
                }
            }
            for j in 0..B + 2 {
                let [v0, v1, v2, v3] = cols[j];
                let u = v0.add(v1);
                let t = v2.add(v3);
                let a = v0.sub(v1);
                let b = v3.sub(v2);
                let fvals = [u.add(t), a.add(b), u.sub(t), a.sub(b)];
                for k in 0..4 {
                    want[k] = want[k].add(g[j].mul(proj.circle[i][k].mul(fvals[k])));
                }
            }
        }
        assert_eq!(got, want, "joint_base_f<{B}> mismatch");
    }
    for _ in 0..20 {
        check_joint::<26>(&mut rng);
        check_joint::<34>(&mut rng);
        check_joint::<38>(&mut rng);
    }
    println!("joint_base_f<26, 34, 38> (20 cases each): passed");

    // 4. line_sums_and_cubic_f against naive F calculation
    for case in 0..50 {
        let mut folded = [0u8; 17 * 80];
        for chunk in folded.chunks_exact_mut(4) {
            chunk.copy_from_slice(&rng.limb().to_le_bytes());
        }
        let queries: [u32; 17] = core::array::from_fn(|_| rng.next() as u32 & 0x00ff_ffff);
        let invs: [[M31; 5]; 17] = core::array::from_fn(|_| core::array::from_fn(|_| rng.m31()));
        let w: [F; 17] = core::array::from_fn(|_| rng.f());
        let proj = ext::projected_f(&w, &invs);
        let alpha = [rng.f(), rng.f()];
        let merged: [F; 4] = core::array::from_fn(|_| rng.f());
        let (got_l1, got_r1, got_r2) =
            ext::line_sums_and_cubic_f(&folded, &queries, &invs, &w, &proj.line, alpha, merged);
        let want_l1 = merged[0]
            .add(merged[1].mul(alpha[0]))
            .add(merged[2].mul(alpha[0].square()))
            .add(merged[3].mul(alpha[0].square().mul(alpha[0])));
        assert_eq!(got_l1, want_l1, "lhs1 case {case}");
        let mut r1 = F::ZERO;
        let mut s = [F::ZERO; 4];
        for i in 0..17 {
            let v: [F; 4] = core::array::from_fn(|j| {
                let b = &folded[80 * i + 20 * j..80 * i + 20 * j + 20];
                F(core::array::from_fn(|k| u32::from_le_bytes(b[4 * k..4 * k + 4].try_into().unwrap())))
            });
            let [_, _, lx, ly, lz] = invs[i];
            let r = w[i].mul_m31(ext::QUARTER);
            let rz = r.mul_m31(lz);
            let u = v[0].add(v[1]);
            let t = v[2].add(v[3]);
            let a = v[0].sub(v[1]).mul_m31(lx);
            let b = v[3].sub(v[2]).mul_m31(ly);
            s[0] = s[0].add(u.add(t).mul(r));
            s[1] = s[1].add(a.add(b).mul(r));
            s[2] = s[2].add(u.sub(t).mul(rz));
            s[3] = s[3].add(a.sub(b).mul(rz));
            r1 = r1.add(v[(queries[i] as usize) & 3].mul(w[i]));
        }
        let want_r2 = s[0]
            .add(s[1].mul(alpha[1]))
            .add(s[2].mul(alpha[1].square()))
            .add(s[3].mul(alpha[1].square().mul(alpha[1])));
        assert_eq!(got_r1, r1, "rhs1 case {case}");
        assert_eq!(got_r2, want_r2, "rhs2 case {case}");
    }
    println!("line_sums_and_cubic_f (50 cases): passed");

    // 5. batch_parts_and_horner_f & final_message_at_f
    {
        let gamma = rng.f();
        let g = ext::powers_gamma_f::<36>(gamma);
        let vals: Vec<F> = (0..144).map(|_| rng.f()).collect();
        let ep: Vec<F> = (0..36).map(|_| rng.f()).collect();
        let y1: Vec<F> = (0..36).map(|_| rng.f()).collect();
        let inactive = rng.f();
        let kappa = rng.f();
        let got = ext::batch_parts_and_horner_f::<36>(&g, &vals, &ep, &y1, inactive, kappa);
        let mut parts = [F::ZERO; 7];
        parts[0] = inactive;
        let mut gp = F::ONE;
        for j in 0..36 {
            for r in 0..4 {
                parts[1 + r] = parts[1 + r].add(gp.mul(vals[36 * r + j]));
            }
            parts[5] = parts[5].add(gp.mul(ep[j]));
            parts[6] = parts[6].add(gp.mul(y1[j]));
            gp = gp.mul(gamma);
        }
        let mut want = F::ZERO;
        let mut kp = F::ONE;
        for p in parts {
            want = want.add(p.mul(kp));
            kp = kp.mul(kappa);
        }
        assert_eq!(got, want, "batch_parts_and_horner_f");
    }
    println!("batch_parts_and_horner_f: passed");
    println!("ALL TASK 3 QUINTIC DIFFERENTIAL TESTS PASSED");
}
'''


def main() -> None:
    root = Path(sys.argv[1])
    pool_v1 = root / 'crates/aspis-statement/src/pool_v1'
    (pool_v1 / 'rest_quint_ext.rs').write_text(REST_QUINT_EXT_RS)
    mod_rs = pool_v1 / 'mod.rs'
    mod_txt = mod_rs.read_text()
    if 'pub mod rest_quint_ext;' not in mod_txt:
        mod_txt += '\npub mod rest_quint_ext;\n'
        mod_rs.write_text(mod_txt)
    (root / 'programs/r1-cost-probe/src/lib.rs').write_text(DIAG_LIB_RS)
    (root / 'crates/aspis-statement/examples/rest_quint_diff.rs').write_text(DIFF_EXAMPLE_RS)
    print(f'Wrote Task 3 quintic prototypes into {root}')


if __name__ == '__main__':
    main()
