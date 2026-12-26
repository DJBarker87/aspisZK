#!/usr/bin/env python3
r"""Opt 2: Real `Prepared` modular matrix for F, low-register `mul_raw`/`square`,
zero-copy `wide_round_f5`, and 4x-unrolled `canonical_scan_f5`.

Protocol-preserving: zero change to proof bytes, transcript, or verification equations.
Usage: python3 bincu_opt2_field_wide.py [workspace_root]
"""
from pathlib import Path
import sys


def replace_once(path: Path, old: str, new: str, label: str) -> None:
    src = path.read_text()
    assert old in src, f"Target not found for {label} in {path}"
    assert src.count(old) == 1, f"Target matched multiple times for {label} in {path}"
    path.write_text(src.replace(old, new, 1))


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")

    # 1. quintic.rs: low-register mul_raw/square, real Prepared matrix, compact DenseDot
    quintic = root / "crates/aspis-core/src/field/quintic.rs"
    replace_once(
        quintic,
        r'''    /// Raw product modulo X^5 - X - 6; each limb is strictly below 50 * P < 2^37.
    #[inline(always)]
    pub fn mul_raw(self, rhs: Self) -> [u64; 5] {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;
        let b0 = rhs.0[0] as u64;
        let b1 = rhs.0[1] as u64;
        let b2 = rhs.0[2] as u64;
        let b3 = rhs.0[3] as u64;
        let b4 = rhs.0[4] as u64;

        let c0 = fold_m31(a0 * b0);
        let c1 = fold_m31(a0 * b1 + a1 * b0);
        let c2 = fold_m31(a0 * b2 + a1 * b1 + a2 * b0);
        let c3 = fold_m31(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let c4 = fold_m31(fold_m31(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) + a4 * b0);
        let c5 = fold_m31(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        let c6 = fold_m31(a2 * b4 + a3 * b3 + a4 * b2);
        let c7 = fold_m31(a3 * b4 + a4 * b3);
        let c8 = fold_m31(a4 * b4);

        [
            c0 + 6 * c5,
            c1 + c5 + 6 * c6,
            c2 + c6 + 6 * c7,
            c3 + c7 + 6 * c8,
            c4 + c8,
        ]
    }''',
        r'''    /// Raw product modulo X^5 - X - 6; each limb is strictly below 50 * P < 2^37.
    /// Computes high convolution limbs c5..c8 first so c0..c4 never coexist in registers.
    #[inline(always)]
    pub fn mul_raw(self, rhs: Self) -> [u64; 5] {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;
        let b0 = rhs.0[0] as u64;
        let b1 = rhs.0[1] as u64;
        let b2 = rhs.0[2] as u64;
        let b3 = rhs.0[3] as u64;
        let b4 = rhs.0[4] as u64;

        let c5 = fold_m31(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        let c6 = fold_m31(a2 * b4 + a3 * b3 + a4 * b2);
        let c7 = fold_m31(a3 * b4 + a4 * b3);
        let c8 = fold_m31(a4 * b4);

        let r0 = fold_m31(a0 * b0) + 6 * c5;
        let r1 = fold_m31(a0 * b1 + a1 * b0) + c5 + 6 * c6;
        let r2 = fold_m31(a0 * b2 + a1 * b1 + a2 * b0) + c6 + 6 * c7;
        let r3 = fold_m31(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0) + c7 + 6 * c8;
        let r4 = fold_m31(fold_m31(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) + a4 * b0) + c8;
        [r0, r1, r2, r3, r4]
    }''',
        "mul_raw",
    )

    replace_once(
        quintic,
        r'''    /// Dedicated 15-multiplication squaring modulo X^5 - X - 6.
    #[inline(always)]
    pub fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;

        let c0 = fold_m31(a0 * a0);
        let c1 = fold_m31(2 * (a0 * a1));
        let c2 = fold_m31(2 * (a0 * a2) + a1 * a1);
        let c3 = fold_m31(2 * (a0 * a3 + a1 * a2));
        let c4 = fold_m31(fold_m31(2 * (a0 * a4 + a1 * a3)) + a2 * a2);
        let c5 = fold_m31(2 * (a1 * a4 + a2 * a3));
        let c6 = fold_m31(2 * (a2 * a4) + a3 * a3);
        let c7 = fold_m31(2 * (a3 * a4));
        let c8 = fold_m31(a4 * a4);

        Self([
            red1(c0 + 6 * c5),
            red1(c1 + c5 + 6 * c6),
            red1(c2 + c6 + 6 * c7),
            red1(c3 + c7 + 6 * c8),
            red1(c4 + c8),
        ])
    }''',
        r'''    /// Dedicated 15-multiplication squaring modulo X^5 - X - 6.
    /// Computes high limbs c5..c8 first to minimize SBF register pressure.
    #[inline(always)]
    pub fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;

        let c5 = fold_m31(2 * (a1 * a4 + a2 * a3));
        let c6 = fold_m31(2 * (a2 * a4) + a3 * a3);
        let c7 = fold_m31(2 * (a3 * a4));
        let c8 = fold_m31(a4 * a4);

        let r0 = red1(fold_m31(a0 * a0) + 6 * c5);
        let r1 = red1(fold_m31(2 * (a0 * a1)) + c5 + 6 * c6);
        let r2 = red1(fold_m31(2 * (a0 * a2) + a1 * a1) + c6 + 6 * c7);
        let r3 = red1(fold_m31(2 * (a0 * a3 + a1 * a2)) + c7 + 6 * c8);
        let r4 = red1(fold_m31(fold_m31(2 * (a0 * a4 + a1 * a3)) + a2 * a2) + c8);
        Self([r0, r1, r2, r3, r4])
    }''',
        "square",
    )

    replace_once(
        quintic,
        r'''#[derive(Clone, Copy)]
pub struct Prepared {
    pub value: Quintic,
}

impl Prepared {
    #[inline(always)]
    pub fn new(value: Quintic) -> Self {
        Self { value }
    }

    #[inline(always)]
    pub fn mul(&self, x: Quintic) -> Quintic {
        self.value.mul(x)
    }
}''',
        r'''/// Precomputed modular multiplication coefficients for a fixed multiplier `b` in
/// F = M31[X] / (X^5 - X - 6). Computing each output limb sequentially keeps only
/// `a0..a4` plus two scratch accumulators live in SBF registers.
#[derive(Clone, Copy)]
pub struct Prepared {
    pub value: Quintic,
    m1: u32,
    m2: u32,
    m3: u32,
    m4: u32,
    s0: u32,
    s1: u32,
    s2: u32,
    s3: u32,
}

impl Prepared {
    #[inline(always)]
    pub fn new(value: Quintic) -> Self {
        let [b0, b1, b2, b3, b4] = value.0;
        let m1 = red1(6 * b1 as u64);
        let m2 = red1(6 * b2 as u64);
        let m3 = red1(6 * b3 as u64);
        let m4 = red1(6 * b4 as u64);
        let s0 = red1(b0 as u64 + b4 as u64);
        let s1 = red1(b1 as u64 + m2 as u64);
        let s2 = red1(b2 as u64 + m3 as u64);
        let s3 = red1(b3 as u64 + m4 as u64);
        Self { value, m1, m2, m3, m4, s0, s1, s2, s3 }
    }

    #[inline(always)]
    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            fold_m31(a0 * b0 as u64 + a1 * self.m4 as u64 + a2 * self.m3 as u64)
                + fold_m31(a3 * self.m2 as u64 + a4 * self.m1 as u64)
                + add.0[0] as u64,
        );
        let r1 = red1(
            fold_m31(a0 * b1 as u64 + a1 * self.s0 as u64 + a2 * self.s3 as u64)
                + fold_m31(a3 * self.s2 as u64 + a4 * self.s1 as u64)
                + add.0[1] as u64,
        );
        let r2 = red1(
            fold_m31(a0 * b2 as u64 + a1 * b1 as u64 + a2 * self.s0 as u64)
                + fold_m31(a3 * self.s3 as u64 + a4 * self.s2 as u64)
                + add.0[2] as u64,
        );
        let r3 = red1(
            fold_m31(a0 * b3 as u64 + a1 * b2 as u64 + a2 * b1 as u64)
                + fold_m31(a3 * self.s0 as u64 + a4 * self.s3 as u64)
                + add.0[3] as u64,
        );
        let r4 = red1(
            fold_m31(a0 * b4 as u64 + a1 * b3 as u64 + a2 * b2 as u64)
                + fold_m31(a3 * b1 as u64 + a4 * self.s0 as u64)
                + add.0[4] as u64,
        );
        Quintic([r0, r1, r2, r3, r4])
    }

    #[inline(always)]
    pub fn mul(&self, x: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            fold_m31(a0 * b0 as u64 + a1 * self.m4 as u64 + a2 * self.m3 as u64)
                + fold_m31(a3 * self.m2 as u64 + a4 * self.m1 as u64),
        );
        let r1 = red1(
            fold_m31(a0 * b1 as u64 + a1 * self.s0 as u64 + a2 * self.s3 as u64)
                + fold_m31(a3 * self.s2 as u64 + a4 * self.s1 as u64),
        );
        let r2 = red1(
            fold_m31(a0 * b2 as u64 + a1 * b1 as u64 + a2 * self.s0 as u64)
                + fold_m31(a3 * self.s3 as u64 + a4 * self.s2 as u64),
        );
        let r3 = red1(
            fold_m31(a0 * b3 as u64 + a1 * b2 as u64 + a2 * b1 as u64)
                + fold_m31(a3 * self.s0 as u64 + a4 * self.s3 as u64),
        );
        let r4 = red1(
            fold_m31(a0 * b4 as u64 + a1 * b3 as u64 + a2 * b2 as u64)
                + fold_m31(a3 * b1 as u64 + a4 * self.s0 as u64),
        );
        Quintic([r0, r1, r2, r3, r4])
    }
}''',
        "Prepared",
    )

    replace_once(
        quintic,
        r'''pub struct DenseDot {
    sums: [u64; 5],
    count: usize,
}

impl DenseDot {
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            sums: [0; 5],
            count: 0,
        }
    }

    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: Quintic) {
        debug_assert!(self.count < 4096);
        let r = x.mul_raw(y);
        self.sums[0] += r[0];
        self.sums[1] += r[1];
        self.sums[2] += r[2];
        self.sums[3] += r[3];
        self.sums[4] += r[4];
        self.count += 1;
    }''',
        r'''pub struct DenseDot {
    sums: [u64; 5],
}

impl DenseDot {
    #[inline(always)]
    pub fn new() -> Self {
        Self { sums: [0; 5] }
    }

    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: Quintic) {
        let r = x.mul_raw(y);
        self.sums[0] += r[0];
        self.sums[1] += r[1];
        self.sums[2] += r[2];
        self.sums[3] += r[3];
        self.sums[4] += r[4];
    }''',
        "DenseDot",
    )

    # 2. f5w24_verify.rs: zero-copy wide_round_f5 + Prepared in wide_round_f5 and batch_parts_and_horner_g_commuted
    verify = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"
    replace_once(
        verify,
        r'''use aspis_core::field::quintic::{
    circle_point_from_param_f, fold_m31, gamma_sample_f, ordinary_sample_f, red1, red_u64,
    DenseDot, Quintic as F, QuinticCirclePoint, P_U32,
};''',
        r'''use aspis_core::field::quintic::{
    circle_point_from_param_f, gamma_sample_f, ordinary_sample_f, red_u64,
    DenseDot, Prepared, Quintic as F, QuinticCirclePoint, P_U32,
};''',
        "verify imports",
    )

    replace_once(
        verify,
        r'''#[inline(never)]
pub fn wide_round_f5(bytes: &[u8], running: F, alpha: F) -> Result<F, Error> {
    if bytes.len() != 27 * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut p = [[0u64; 5]; 28];
    let mut sums = [0u64; 5];
    let mut bad = 0u32;
    for (idx, b) in bytes.chunks_exact(20).enumerate() {
        let l0 = u32::from_le_bytes([b[0], b[1], b[2], b[3]]);
        let l1 = u32::from_le_bytes([b[4], b[5], b[6], b[7]]);
        let l2 = u32::from_le_bytes([b[8], b[9], b[10], b[11]]);
        let l3 = u32::from_le_bytes([b[12], b[13], b[14], b[15]]);
        let l4 = u32::from_le_bytes([b[16], b[17], b[18], b[19]]);
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        let slot = if idx == 0 { 0 } else { idx + 1 };
        p[slot] = [l0 as u64, l1 as u64, l2 as u64, l3 as u64, l4 as u64];
        sums[0] += p[slot][0];
        sums[1] += p[slot][1];
        sums[2] += p[slot][2];
        sums[3] += p[slot][3];
        sums[4] += p[slot][4];
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    // Reconstruct omitted linear coefficient c1 = running - 2*c0 - sum_{j=2}^{27} c_j.
    let mut k = 0;
    while k < 5 {
        let s = red_u64(sums[k] + p[0][k]);
        let c1 = if running.0[k] >= s {
            running.0[k] - s
        } else {
            running.0[k] + P_U32 - s
        };
        p[1][k] = c1 as u64;
        k += 1;
    }
    let b0 = alpha.0[0] as u64;
    let b1 = alpha.0[1] as u64;
    let b2 = alpha.0[2] as u64;
    let b3 = alpha.0[3] as u64;
    let b4 = alpha.0[4] as u64;
    let mut a = p[27];
    let mut j = 27;
    while j > 0 {
        j -= 1;
        let a0 = a[0];
        let a1 = a[1];
        let a2 = a[2];
        let a3 = a[3];
        let a4 = a[4];
        let c0 = fold_m31(a0 * b0);
        let c1 = fold_m31(a0 * b1 + a1 * b0);
        let c2 = fold_m31(a0 * b2 + a1 * b1 + a2 * b0);
        let c3 = fold_m31(a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0);
        let c4 = fold_m31(fold_m31(a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) + a4 * b0);
        let c5 = fold_m31(a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1);
        let c6 = fold_m31(a2 * b4 + a3 * b3 + a4 * b2);
        let c7 = fold_m31(a3 * b4 + a4 * b3);
        let c8 = fold_m31(a4 * b4);
        let pj = p[j];
        a = [
            red1(c0 + 6 * c5 + pj[0]) as u64,
            red1(c1 + c5 + 6 * c6 + pj[1]) as u64,
            red1(c2 + c6 + 6 * c7 + pj[2]) as u64,
            red1(c3 + c7 + 6 * c8 + pj[3]) as u64,
            red1(c4 + c8 + pj[4]) as u64,
        ];
    }
    let out = [a[0] as u32, a[1] as u32, a[2] as u32, a[3] as u32, a[4] as u32];
    if out[0] >= P_U32 || out[1] >= P_U32 || out[2] >= P_U32 || out[3] >= P_U32 || out[4] >= P_U32 {
        return Err(Error::Semantic);
    }
    Ok(F(out))
}''',
        r'''#[inline(never)]
pub fn wide_round_f5(bytes: &[u8], running: F, alpha: F) -> Result<F, Error> {
    if bytes.len() != 27 * F_BYTES {
        return Err(Error::Semantic);
    }
    let c0 = field_f(bytes, 0);
    let mut bad = (c0.0[0] | c0.0[0].wrapping_add(1))
        | (c0.0[1] | c0.0[1].wrapping_add(1))
        | (c0.0[2] | c0.0[2].wrapping_add(1))
        | (c0.0[3] | c0.0[3].wrapping_add(1))
        | (c0.0[4] | c0.0[4].wrapping_add(1));
    let mut s0 = 2 * c0.0[0] as u64;
    let mut s1 = 2 * c0.0[1] as u64;
    let mut s2 = 2 * c0.0[2] as u64;
    let mut s3 = 2 * c0.0[3] as u64;
    let mut s4 = 2 * c0.0[4] as u64;

    let mut idx = 1usize;
    while idx < 27 {
        let v = field_f(bytes, idx);
        let l0 = v.0[0];
        let l1 = v.0[1];
        let l2 = v.0[2];
        let l3 = v.0[3];
        let l4 = v.0[4];
        bad |= (l0 | l0.wrapping_add(1))
            | (l1 | l1.wrapping_add(1))
            | (l2 | l2.wrapping_add(1))
            | (l3 | l3.wrapping_add(1))
            | (l4 | l4.wrapping_add(1));
        s0 += l0 as u64;
        s1 += l1 as u64;
        s2 += l2 as u64;
        s3 += l3 as u64;
        s4 += l4 as u64;
        idx += 1;
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    let sums = [red_u64(s0), red_u64(s1), red_u64(s2), red_u64(s3), red_u64(s4)];
    let mut c1_limbs = [0u32; 5];
    let mut k = 0;
    while k < 5 {
        c1_limbs[k] = if running.0[k] >= sums[k] {
            running.0[k] - sums[k]
        } else {
            running.0[k] + P_U32 - sums[k]
        };
        k += 1;
    }
    let c1 = F(c1_limbs);
    let p_alpha = Prepared::new(alpha);
    let mut acc = field_f(bytes, 26);
    let mut j = 26usize;
    while j > 1 {
        j -= 1;
        acc = p_alpha.mul_add(acc, field_f(bytes, j));
    }
    acc = p_alpha.mul_add(acc, c1);
    acc = p_alpha.mul_add(acc, c0);
    Ok(acc)
}''',
        "wide_round_f5",
    )

    replace_once(
        verify,
        r'''#[inline(never)]
fn batch_parts_and_horner_g_commuted(
    g: &[G; COLS],
    values: &[F],
    ood_bytes: &[u8],
    inactive: G,
    kappa: F,
) -> G {
    let mut h = [F::ZERO; COLS];
    let mut j = 0usize;
    while j < COLS {
        let mut v = field_f(ood_bytes, 2 * COLS + j);
        v = v.mul_add(kappa, field_f(ood_bytes, COLS + j));
        v = v.mul_add(kappa, field_f(ood_bytes, j));
        v = v.mul_add(kappa, values[3 * COLS + j]);
        v = v.mul_add(kappa, values[2 * COLS + j]);
        v = v.mul_add(kappa, values[COLS + j]);
        h[j] = v.mul_add(kappa, values[j]);
        j += 1;
    }''',
        r'''#[inline(never)]
fn batch_parts_and_horner_g_commuted(
    g: &[G; COLS],
    values: &[F],
    ood_bytes: &[u8],
    inactive: G,
    kappa: F,
) -> G {
    let p_kappa = Prepared::new(kappa);
    let mut h = [F::ZERO; COLS];
    let mut j = 0usize;
    while j < COLS {
        let mut v = field_f(ood_bytes, 2 * COLS + j);
        v = p_kappa.mul_add(v, field_f(ood_bytes, COLS + j));
        v = p_kappa.mul_add(v, field_f(ood_bytes, j));
        v = p_kappa.mul_add(v, values[3 * COLS + j]);
        v = p_kappa.mul_add(v, values[2 * COLS + j]);
        v = p_kappa.mul_add(v, values[COLS + j]);
        h[j] = p_kappa.mul_add(v, values[j]);
        j += 1;
    }''',
        "batch_parts_and_horner_g_commuted",
    )

    # 3. f5w24_one_tx.rs: Prepared in equality_tables_f5
    one_tx = root / "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
    replace_once(
        one_tx,
        r'''    for b in 2..6 {
        for j in 0..n {
            let high = eq[j].mul(r[b]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
        }
        n *= 2;
    }''',
        r'''    for b in 2..6 {
        let pr = aspis_core::field::quintic::Prepared::new(r[b]);
        for j in 0..n {
            let high = pr.mul(eq[j]);
            eq[j + n] = high;
            eq[j] = eq[j].sub(high);
        }
        n *= 2;
    }''',
        "equality_tables_f5",
    )

    # 4. f5w24_terminal.rs: Prepared in theta Horner
    term = root / "crates/aspis-statement/src/pool_v1/f5w24_terminal.rs"
    replace_once(
        term,
        r'''    let theta = wide[12];
    let mut comp = copy.residual2.mul_add(theta, copy.residual1);
    let mut i = semantic.len();
    while i > 0 {
        i -= 1;
        comp = comp.mul_add(theta, semantic[i]);
    }
    let mut i = poseidon.len();
    while i > 0 {
        i -= 1;
        comp = comp.mul_add(theta, poseidon[i]);
    }''',
        r'''    let p_theta = Prepared::new(wide[12]);
    let mut comp = p_theta.mul_add(copy.residual2, copy.residual1);
    let mut i = semantic.len();
    while i > 0 {
        i -= 1;
        comp = p_theta.mul_add(comp, semantic[i]);
    }
    let mut i = poseidon.len();
    while i > 0 {
        i -= 1;
        comp = p_theta.mul_add(comp, poseidon[i]);
    }''',
        "terminal_f5w24 theta Horner",
    )

    # 5. f5w24_format.rs: 4x-unrolled scan_words_canonical
    fmt = root / "crates/aspis-r1-cost-probe/src/f5w24_format.rs"
    replace_once(
        fmt,
        r'''#[inline(always)]
fn scan_words_canonical(slice: &[u8]) -> bool {
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut bad = 0u64;
    let mut chunks = slice.chunks_exact(8);
    for b in &mut chunks {
        let w = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        bad |= w | w.wrapping_add(ONES);
    }
    if bad & HIGHS != 0 {
        return false;
    }
    let rem = chunks.remainder();
    if rem.len() == 4 {
        let v = u32::from_le_bytes([rem[0], rem[1], rem[2], rem[3]]);
        if v >= aspis_core::field::P {
            return false;
        }
    } else if !rem.is_empty() {
        return false;
    }
    true
}''',
        r'''#[inline(always)]
fn scan_words_canonical(slice: &[u8]) -> bool {
    const ONES: u64 = 0x0000_0001_0000_0001;
    const HIGHS: u64 = 0x8000_0000_8000_0000;
    let mut bad = 0u64;
    let mut chunks32 = slice.chunks_exact(32);
    for b in &mut chunks32 {
        let w0 = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        let w1 = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
        let w2 = u64::from_le_bytes([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]);
        let w3 = u64::from_le_bytes([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]);
        bad |= w0 | w0.wrapping_add(ONES)
            | w1 | w1.wrapping_add(ONES)
            | w2 | w2.wrapping_add(ONES)
            | w3 | w3.wrapping_add(ONES);
    }
    let mut chunks8 = chunks32.remainder().chunks_exact(8);
    for b in &mut chunks8 {
        let w = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
        bad |= w | w.wrapping_add(ONES);
    }
    if bad & HIGHS != 0 {
        return false;
    }
    let rem = chunks8.remainder();
    if rem.len() == 4 {
        let v = u32::from_le_bytes([rem[0], rem[1], rem[2], rem[3]]);
        if v >= aspis_core::field::P {
            return false;
        }
    } else if !rem.is_empty() {
        return false;
    }
    true
}''',
        "scan_words_canonical",
    )
    print("Applied bincu_opt2_field_wide.py cleanly.")


if __name__ == "__main__":
    main()
