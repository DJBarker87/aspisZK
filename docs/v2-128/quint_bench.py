#!/usr/bin/env python3
"""Generate reproducible SBF prototypes for quintic F = M31[X]/(X^5 - X - 6)
terminal sections (Task 1) and Poseidon2 semantic digest widening in F and E (Task 2).

Applies only to a disposable copy of the OPENING2 source tree on the build host.
Never modifies the pinned release tree or existing overlays.
"""
from pathlib import Path
import sys

QUINT_FIELD_RS = r'''#![allow(dead_code, unused_imports)]
//! Tuned delayed-reduction arithmetic for F = M31[X] / (X^5 - X - 6).
//! Drop-in replacement interface matching `point_field.rs`.

pub use aspis_core::field::M31;

pub const P_U64: u64 = 2_147_483_647;
pub const P_U32: u32 = 2_147_483_647;

#[inline(always)]
pub const fn fold_m31(x: u64) -> u64 {
    (x & P_U64) + (x >> 31)
}

/// Exact single-fold reduction for any `x < P * 2^31` (holds for all raw outputs < 500 * P).
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    let v = fold_m31(x);
    (if v >= P_U64 { v - P_U64 } else { v }) as u32
}

/// Exact reduction for any `x: u64`.
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    let v = fold_m31(fold_m31(x));
    (if v >= P_U64 { v - P_U64 } else { v }) as u32
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Quintic(pub [u32; 5]);

pub type QM31 = Quintic;
pub type PreparedQm31Multiplier = Prepared;

impl Quintic {
    pub const ZERO: Self = Self([0; 5]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);
    pub const X: Self = Self([0, 1, 0, 0, 0]);
    pub const V: Self = Self::X;

    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self([v.0, 0, 0, 0, 0])
    }

    #[inline(always)]
    pub fn from_limbs(limbs: [u32; 5]) -> Option<Self> {
        if limbs[0] < P_U32
            && limbs[1] < P_U32
            && limbs[2] < P_U32
            && limbs[3] < P_U32
            && limbs[4] < P_U32
        {
            Some(Self(limbs))
        } else {
            None
        }
    }

    #[inline(always)]
    pub const fn to_limbs(self) -> [u32; 5] {
        self.0
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let mut out = [0u32; 5];
        let mut i = 0;
        while i < 5 {
            let s = self.0[i] + rhs.0[i];
            out[i] = if s >= P_U32 { s - P_U32 } else { s };
            i += 1;
        }
        Self(out)
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let mut out = [0u32; 5];
        let mut i = 0;
        while i < 5 {
            let a = self.0[i];
            let b = rhs.0[i];
            out[i] = if a >= b { a - b } else { a + (P_U32 - b) };
            i += 1;
        }
        Self(out)
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        let mut out = [0u32; 5];
        let mut i = 0;
        while i < 5 {
            out[i] = if self.0[i] == 0 { 0 } else { P_U32 - self.0[i] };
            i += 1;
        }
        Self(out)
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        self.add(self)
    }

    #[inline(always)]
    pub fn mul_m31(self, rhs: M31) -> Self {
        let s = rhs.0 as u64;
        Self([
            red1(self.0[0] as u64 * s),
            red1(self.0[1] as u64 * s),
            red1(self.0[2] as u64 * s),
            red1(self.0[3] as u64 * s),
            red1(self.0[4] as u64 * s),
        ])
    }

    /// Raw product modulo X^5 - X - 6; each limb is strictly below 50 * P < 2^37.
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
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let r = self.mul_raw(rhs);
        Self([red1(r[0]), red1(r[1]), red1(r[2]), red1(r[3]), red1(r[4])])
    }

    /// Fused multiply-add for Horner evaluation: `self * rhs + add`, single final fold.
    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let r = self.mul_raw(rhs);
        Self([
            red1(r[0] + add.0[0] as u64),
            red1(r[1] + add.0[1] as u64),
            red1(r[2] + add.0[2] as u64),
            red1(r[3] + add.0[3] as u64),
            red1(r[4] + add.0[4] as u64),
        ])
    }

    /// Dedicated 15-multiplication squaring modulo X^5 - X - 6.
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
    }

    #[inline(always)]
    pub fn pow5(self) -> Self {
        let s = self.square();
        s.square().mul(self)
    }

    #[inline(always)]
    pub fn add_m31(self, c: u32) -> Self {
        let s = self.0[0] + c;
        let l0 = if s >= P_U32 { s - P_U32 } else { s };
        Self([l0, self.0[1], self.0[2], self.0[3], self.0[4]])
    }
}

#[derive(Clone, Copy)]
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
}

/// Injective base-4 packing in F using the M31-linearly independent basis {1, X, X^2, X^3}.
#[inline(always)]
pub fn qm31_pack_base4(x: &[Quintic]) -> Quintic {
    let x0 = x[0].0;
    let x1 = x[1].0;
    let x2 = x[2].0;
    let x3 = x[3].0;
    let t0 = x1[4] as u64 + x2[3] as u64 + x3[2] as u64;
    let t1 = x2[4] as u64 + x3[3] as u64;
    Quintic([
        red1(x0[0] as u64 + 6 * t0),
        red1(x0[1] as u64 + x1[0] as u64 + t0 + 6 * t1),
        red1(x0[2] as u64 + x1[1] as u64 + x2[0] as u64 + t1 + 6 * x3[4] as u64),
        red1(x0[3] as u64 + x1[2] as u64 + x2[1] as u64 + x3[0] as u64 + x3[4] as u64),
        red1(x0[4] as u64 + x1[3] as u64 + x2[2] as u64 + x3[1] as u64),
    ])
}

/// Delayed-reduction dense dot product in F.
/// Each raw product limb is < 50 * P < 2^37, so up to 4096 terms stay < 2^49 << 2^64.
pub struct DenseDot {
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
    }

    #[inline(always)]
    pub fn finish(self) -> Quintic {
        Quintic([
            red_u64(self.sums[0]),
            red_u64(self.sums[1]),
            red_u64(self.sums[2]),
            red_u64(self.sums[3]),
            red_u64(self.sums[4]),
        ])
    }
}

/// Delayed-reduction scalar dot product in F (4-product fold cadence).
pub struct ScalarDot {
    sums: [u64; 5],
    count: usize,
}

impl ScalarDot {
    #[inline(always)]
    pub fn new() -> Self {
        Self {
            sums: [0; 5],
            count: 0,
        }
    }

    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: M31) {
        let s = y.0 as u64;
        self.sums[0] += x.0[0] as u64 * s;
        self.sums[1] += x.0[1] as u64 * s;
        self.sums[2] += x.0[2] as u64 * s;
        self.sums[3] += x.0[3] as u64 * s;
        self.sums[4] += x.0[4] as u64 * s;
        self.count += 1;
        if self.count & 3 == 0 {
            self.sums[0] = fold_m31(self.sums[0]);
            self.sums[1] = fold_m31(self.sums[1]);
            self.sums[2] = fold_m31(self.sums[2]);
            self.sums[3] = fold_m31(self.sums[3]);
            self.sums[4] = fold_m31(self.sums[4]);
        }
    }

    #[inline(always)]
    pub fn finish(self) -> Quintic {
        Quintic([
            red_u64(self.sums[0]),
            red_u64(self.sums[1]),
            red_u64(self.sums[2]),
            red_u64(self.sums[3]),
            red_u64(self.sums[4]),
        ])
    }
}

#[inline(always)]
pub fn qm31_m31_dot(x: &[Quintic], w: &[M31]) -> Quintic {
    let mut dot = ScalarDot::new();
    let mut i = 0;
    while i < x.len() {
        dot.push(x[i], w[i]);
        i += 1;
    }
    dot.finish()
}

#[inline(always)]
pub fn qm31_sum_products3_prepared(x: &[Prepared; 3], y: &[Quintic; 3]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0].value, y[0]);
    dot.push(x[1].value, y[1]);
    dot.push(x[2].value, y[2]);
    dot.finish()
}

#[inline(always)]
pub fn qm31_sum_products2(x: [Quintic; 2], y: [Quintic; 2]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0], y[0]);
    dot.push(x[1], y[1]);
    dot.finish()
}

#[inline(always)]
pub fn qm31_sum_products3(x: [Quintic; 3], y: [Quintic; 3]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0], y[0]);
    dot.push(x[1], y[1]);
    dot.push(x[2], y[2]);
    dot.finish()
}

#[inline(always)]
pub fn qm31_sum_products4(x: [Quintic; 4], y: [Quintic; 4]) -> Quintic {
    let mut dot = DenseDot::new();
    dot.push(x[0], y[0]);
    dot.push(x[1], y[1]);
    dot.push(x[2], y[2]);
    dot.push(x[3], y[3]);
    dot.finish()
}
'''

QUINT_POSEIDON_RS = r'''#![allow(dead_code, unused_imports)]
//! State-only Poseidon2 terminal evaluators for:
//! - Width-16 (4+14+4 = 22 rounds, 4 packed lanes) in F
//! - Width-24 (Plonky3 0.6.1: 4+22+4 = 30 rounds, 6 packed lanes) in F and in E
//! - Two domain-separated width-16 permutations (32 cols, 8 packed lanes) in F and in E

use super::quint_field::{
    self as qf, qm31_m31_dot, qm31_pack_base4, qm31_sum_products3_prepared, red1, red_u64,
    Prepared as QPrepared, Quintic as F, M31, P_U64,
};
use super::point_field::{
    self as ef, qm31_m31_dot as e_m31_dot, qm31_pack_base4 as e_pack_base4,
    qm31_sum_products3_prepared as e_sum3_prepared, Prepared as EPrepared, QM31 as E, K,
};
use aspis_core::field::{CM31, P as P_M31};
use crate::poseidon2::{EXTERNAL_FINAL, EXTERNAL_INITIAL, INTERNAL, POSEIDON2_WIDTH, RATE};

pub const STATE_ONLY_POSEIDON_COLUMNS: usize = 16;
pub const STATE_ONLY_POSEIDON_PACKED_LANES: usize = 4;
pub const STATE_ONLY_POSEIDON_BLOCK_ROWS: usize = 16;

// Pinned Plonky3 0.6.1 width-24 Poseidon2-M31 constants (R_F = 8 = 4+4, R_P = 22).
pub const EXTERNAL_INITIAL_24: [[u32; 24]; 4] = [
    [
        0x1feaba61, 0x53224454, 0x6bceb9e2, 0x5019f9b4, 0x48726592, 0x2b22d0a8, 0x6151bbf9,
        0x2f474b21, 0x2eb5f337, 0x3b645d87, 0x0942cef0, 0x65228c52, 0x78ffb30f, 0x4d2837c8,
        0x0e17ac4f, 0x05546686, 0x046c06cc, 0x0b51c3b6, 0x568db763, 0x38b334e4, 0x57f5acf0,
        0x19d32611, 0x77d02f4b, 0x6c82e9b8,
    ],
    [
        0x7148c1b6, 0x08067c75, 0x46d1e8c9, 0x30973b07, 0x20614f3b, 0x5c3ff851, 0x30503329,
        0x4972e7cc, 0x02d1d8bc, 0x09d5bfa6, 0x097104c0, 0x7ba49a34, 0x4a07c2fc, 0x24c1ee69,
        0x28a6ab41, 0x5d9108a0, 0x3a7851c7, 0x1dd495f9, 0x12b49ff4, 0x7bad5760, 0x5fed64c2,
        0x66f5c96c, 0x7eafbd02, 0x39b3593b,
    ],
    [
        0x4a653b49, 0x75091dc1, 0x56e488e0, 0x1704a355, 0x745e4ff3, 0x392ef16e, 0x31e33fdf,
        0x02c28c66, 0x36c3083a, 0x3104d1fa, 0x5b03cda3, 0x6641e1af, 0x37754b56, 0x396f5af9,
        0x1a1a461a, 0x688e26f2, 0x6f829784, 0x1bb91d69, 0x5b788016, 0x704aa5c5, 0x0181869c,
        0x41211e56, 0x0ce803a0, 0x23bff3a0,
    ],
    [
        0x17fb7064, 0x47317220, 0x76914b53, 0x219c1905, 0x16655528, 0x4df35544, 0x60808465,
        0x3350f833, 0x03bccdc7, 0x0a87180a, 0x017a99f5, 0x6e945726, 0x15445504, 0x780533b1,
        0x3b91bf38, 0x3fc77eb1, 0x4b4d960e, 0x3cd93d2e, 0x0ea4e976, 0x1d5306cc, 0x3a7ac284,
        0x0ec22934, 0x4d979713, 0x51a41c65,
    ],
];

pub const EXTERNAL_FINAL_24: [[u32; 24]; 4] = [
    [
        0x1c662299, 0x057c955a, 0x7ab6c0f2, 0x25a6ad0a, 0x75850b58, 0x48fd3793, 0x0b4366b1,
        0x0fdd0d49, 0x7db419f9, 0x49b9cc0f, 0x48949716, 0x29c35890, 0x76445485, 0x1c27d30c,
        0x10aa7a3b, 0x30f34fb6, 0x6fe06435, 0x02135ecd, 0x6caaba96, 0x3eb290d0, 0x22fd8d3b,
        0x768b1525, 0x5be95814, 0x523d7fe9,
    ],
    [
        0x55e94cec, 0x47c42e1f, 0x1aa53b5e, 0x2fd1fe7e, 0x59230e91, 0x7472da66, 0x6443f2df,
        0x2d9de19d, 0x6f7f6a84, 0x77800430, 0x0f014bc8, 0x7bf3d095, 0x26afd318, 0x582561f7,
        0x5ee3198c, 0x6acc0000, 0x2f315e26, 0x27cac040, 0x2595081e, 0x5963b7da, 0x7e073565,
        0x6cf3f5f1, 0x09f8a3a4, 0x0da8ccfe,
    ],
    [
        0x60be2365, 0x7ed742f5, 0x668b8031, 0x4bb03494, 0x59019333, 0x700e2878, 0x1cc45856,
        0x1d1617f7, 0x7b988da6, 0x4eb4936c, 0x78c9f87e, 0x63ce3e94, 0x7178341b, 0x45bc2f86,
        0x05b775bc, 0x704b0244, 0x29eed278, 0x47f43032, 0x2127b2e5, 0x1997903f, 0x24b3ce03,
        0x0c32298c, 0x7d2b6f3a, 0x17fcaa81,
    ],
    [
        0x72f37fef, 0x3028e7a9, 0x5edd4d96, 0x1f96583b, 0x4cd6918a, 0x14880f0e, 0x69170359,
        0x173cbd33, 0x0969e7f4, 0x6e7f23ab, 0x6182ea87, 0x4dcb1f5c, 0x585fa113, 0x729cb3b6,
        0x01b3a27a, 0x1ba173e7, 0x4b33bcea, 0x63d93bbb, 0x6b3fbf99, 0x6f17e9d1, 0x0c3dd8ba,
        0x0bc1f9a8, 0x64d3f370, 0x465a6a18,
    ],
];

pub const INTERNAL_24: [u32; 22] = [
    0x22776a11, 0x5fa34268, 0x1415528d, 0x563fbd14, 0x34f45244, 0x120ea1b6, 0x261368a5, 0x27665ec1,
    0x36be2805, 0x345c4784, 0x17efdcc1, 0x393e6530, 0x6da0b4b8, 0x31e5ded3, 0x675b27ac, 0x0ae88c30,
    0x577841cc, 0x5fe06dec, 0x56b0691a, 0x7242de1f, 0x3c377529, 0x339b7523,
];

pub const INTERNAL_SHIFTS_16: [u8; 15] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 13, 14, 15, 16];
pub const INTERNAL_SHIFTS_24: [u8; 23] = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateOnlyPoseidonOpenings {
    pub z: [F; 16],
    pub succ_z: [F; 16],
    pub xor12_z: [F; 16],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StateOnlyPoseidonSelectors {
    pub block: F,
    pub local: [F; 16],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24OpeningsF {
    pub z: [F; 24],
    pub succ_z: [F; 24],
    pub xor12_z: [F; 24],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24SelectorsF {
    pub block: F,
    pub local: [F; 32],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24OpeningsE {
    pub z: [E; 24],
    pub succ_z: [E; 24],
    pub xor12_z: [E; 24],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Poseidon24SelectorsE {
    pub block: E,
    pub local: [E; 32],
}

// ============================================================================
// F linear layers and constant interpolation (generic in width W = 16 or 24)
// ============================================================================

#[inline(always)]
fn mat4_row_f(input: &[[u32; 5]; 4], output: usize) -> F {
    let mut out = [0u32; 5];
    let mut limb = 0;
    while limb < 5 {
        let a = input[0][limb] as u64;
        let b = input[1][limb] as u64;
        let c = input[2][limb] as u64;
        let d = input[3][limb] as u64;
        let raw = match output {
            0 => 2 * a + 3 * b + c + d,
            1 => a + 2 * b + 3 * c + d,
            2 => a + b + 2 * c + 3 * d,
            _ => 3 * a + b + c + 2 * d,
        };
        out[limb] = red1(raw);
        limb += 1;
    }
    F(out)
}

#[inline(never)]
pub fn external_linear_lazy_f<const W: usize>(state: &mut [F; W]) {
    let groups = W / 4;
    let mut g = 0;
    while g < groups {
        let s = 4 * g;
        let inp = [state[s].0, state[s + 1].0, state[s + 2].0, state[s + 3].0];
        state[s] = mat4_row_f(&inp, 0);
        state[s + 1] = mat4_row_f(&inp, 1);
        state[s + 2] = mat4_row_f(&inp, 2);
        state[s + 3] = mat4_row_f(&inp, 3);
        g += 1;
    }
    let mut sums = [[0u64; 5]; 4];
    let mut col = 0;
    while col < 4 {
        let mut limb = 0;
        while limb < 5 {
            let mut acc = 0u64;
            let mut row = 0;
            while row < groups {
                acc += state[4 * row + col].0[limb] as u64;
                row += 1;
            }
            sums[col][limb] = acc;
            limb += 1;
        }
        col += 1;
    }
    let mut idx = 0;
    while idx < W {
        let c = idx & 3;
        let cur = state[idx].0;
        state[idx] = F([
            red1(cur[0] as u64 + sums[c][0]),
            red1(cur[1] as u64 + sums[c][1]),
            red1(cur[2] as u64 + sums[c][2]),
            red1(cur[3] as u64 + sums[c][3]),
            red1(cur[4] as u64 + sums[c][4]),
        ]);
        idx += 1;
    }
}

/// Fused local M_4 + pack_base4({1, X, X^2, X^3}) in F.
/// Max raw output limb is 19 * 7 * P = 133 * P < 2^39 << P * 2^31.
#[inline(always)]
fn external_local_packed_f(inp: [F; 4]) -> F {
    let mut local = [[0u64; 5]; 4];
    let mut limb = 0;
    while limb < 5 {
        let a = inp[0].0[limb] as u64;
        let b = inp[1].0[limb] as u64;
        let c = inp[2].0[limb] as u64;
        let d = inp[3].0[limb] as u64;
        local[0][limb] = 2 * a + 3 * b + c + d;
        local[1][limb] = a + 2 * b + 3 * c + d;
        local[2][limb] = a + b + 2 * c + 3 * d;
        local[3][limb] = 3 * a + b + c + 2 * d;
        limb += 1;
    }
    let t0 = local[1][4] + local[2][3] + local[3][2];
    let t1 = local[2][4] + local[3][3];
    F([
        red1(local[0][0] + 6 * t0),
        red1(local[0][1] + local[1][0] + t0 + 6 * t1),
        red1(local[0][2] + local[1][1] + local[2][0] + t1 + 6 * local[3][4]),
        red1(local[0][3] + local[1][2] + local[2][1] + local[3][0] + local[3][4]),
        red1(local[0][4] + local[1][3] + local[2][2] + local[3][1]),
    ])
}

#[inline(never)]
pub fn external_linear_packed_f<const W: usize, const G: usize>(state: [F; W]) -> [F; G] {
    let mut local_packed = [F::ZERO; G];
    let mut sum = F::ZERO;
    let mut g = 0;
    while g < G {
        let s = 4 * g;
        let lp = external_local_packed_f([state[s], state[s + 1], state[s + 2], state[s + 3]]);
        local_packed[g] = lp;
        sum = sum.add(lp);
        g += 1;
    }
    let mut out = [F::ZERO; G];
    let mut g = 0;
    while g < G {
        out[g] = local_packed[g].add(sum);
        g += 1;
    }
    out
}

#[inline(never)]
pub fn internal_linear_lazy_f<const W: usize>(state: &mut [F; W], shifts: &[u8]) {
    let old0 = state[0].0;
    let mut part = [0u64; 5];
    let mut lane = 1;
    while lane < W {
        let l = state[lane].0;
        part[0] += l[0] as u64;
        part[1] += l[1] as u64;
        part[2] += l[2] as u64;
        part[3] += l[3] as u64;
        part[4] += l[4] as u64;
        lane += 1;
    }
    let full = [
        part[0] + old0[0] as u64,
        part[1] + old0[1] as u64,
        part[2] + old0[2] as u64,
        part[3] + old0[3] as u64,
        part[4] + old0[4] as u64,
    ];
    state[0] = F([
        red1(part[0] + P_U64 - old0[0] as u64),
        red1(part[1] + P_U64 - old0[1] as u64),
        red1(part[2] + P_U64 - old0[2] as u64),
        red1(part[3] + P_U64 - old0[3] as u64),
        red1(part[4] + P_U64 - old0[4] as u64),
    ]);
    let mut lane = 1;
    while lane < W {
        let sh = shifts[lane - 1] as u32;
        let l = state[lane].0;
        state[lane] = F([
            red1(full[0] + ((l[0] as u64) << sh)),
            red1(full[1] + ((l[1] as u64) << sh)),
            red1(full[2] + ((l[2] as u64) << sh)),
            red1(full[3] + ((l[3] as u64) << sh)),
            red1(full[4] + ((l[4] as u64) << sh)),
        ]);
        lane += 1;
    }
}

#[inline(always)]
fn interp3_f<const W: usize>(w: [F; 3], c0: &[u32; W], c1: &[u32; W], c2: &[u32; W]) -> [F; W] {
    let mut out = [F::ZERO; W];
    let mut lane = 0;
    while lane < W {
        let k0 = c0[lane] as u64;
        let k1 = c1[lane] as u64;
        let k2 = c2[lane] as u64;
        out[lane] = F([
            red_u64(w[0].0[0] as u64 * k0 + w[1].0[0] as u64 * k1 + w[2].0[0] as u64 * k2),
            red_u64(w[0].0[1] as u64 * k0 + w[1].0[1] as u64 * k1 + w[2].0[1] as u64 * k2),
            red_u64(w[0].0[2] as u64 * k0 + w[1].0[2] as u64 * k1 + w[2].0[2] as u64 * k2),
            red_u64(w[0].0[3] as u64 * k0 + w[1].0[3] as u64 * k1 + w[2].0[3] as u64 * k2),
            red_u64(w[0].0[4] as u64 * k0 + w[1].0[4] as u64 * k1 + w[2].0[4] as u64 * k2),
        ]);
        lane += 1;
    }
    out
}

#[inline(never)]
fn full_round_m31_f<const W: usize>(mut state: [F; W], rc: &[u32; W]) -> [F; W] {
    let mut lane = 0;
    while lane < W {
        state[lane] = state[lane].add_m31(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_lazy_f(&mut state);
    state
}

#[inline(never)]
fn full_round_m31_packed_f<const W: usize, const G: usize>(mut state: [F; W], rc: &[u32; W]) -> [F; G] {
    let mut lane = 0;
    while lane < W {
        state[lane] = state[lane].add_m31(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_packed_f::<W, G>(state)
}

#[inline(never)]
fn full_round_f<const W: usize>(mut state: [F; W], rc: [F; W]) -> [F; W] {
    let mut lane = 0;
    while lane < W {
        state[lane] = state[lane].add(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_lazy_f(&mut state);
    state
}

#[inline(never)]
fn full_round_packed_f<const W: usize, const G: usize>(mut state: [F; W], rc: [F; W]) -> [F; G] {
    let mut lane = 0;
    while lane < W {
        state[lane] = state[lane].add(rc[lane]).pow5();
        lane += 1;
    }
    external_linear_packed_f::<W, G>(state)
}

#[inline(never)]
fn internal_round_f<const W: usize>(mut state: [F; W], rc: F, shifts: &[u8]) -> [F; W] {
    state[0] = state[0].add(rc).pow5();
    internal_linear_lazy_f(&mut state, shifts);
    state
}

// ============================================================================
// 1. Width-16 Poseidon2 terminal in F (exact mirror of point_poseidon.rs)
// ============================================================================

#[inline(never)]
pub fn evaluate_state_only_poseidon_oracle_projected(
    openings: &StateOnlyPoseidonOpenings,
    selectors: &StateOnlyPoseidonSelectors,
) -> [F; 4] {
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1].add(selectors.local[9]).add(selectors.local[10]);
    let internal_low = selectors.local[2]
        .add(selectors.local[3])
        .add(selectors.local[4])
        .add(selectors.local[5])
        .add(selectors.local[6])
        .add(selectors.local[7])
        .add(selectors.local[8]);

    let mut lead_state = openings.z;
    let mut lane = 0;
    while lane < RATE {
        lead_state[lane] = lead_state[lane].add(openings.xor12_z[lane]);
        lane += 1;
    }
    external_linear_lazy_f(&mut lead_state);
    let leading = full_round_m31_packed_f::<16, 4>(
        full_round_m31_f(lead_state, &EXTERNAL_INITIAL[0]),
        &EXTERNAL_INITIAL[1],
    );

    let full_w = [selectors.local[1], selectors.local[9], selectors.local[10]];
    let full_even = interp3_f(full_w, &EXTERNAL_INITIAL[2], &EXTERNAL_FINAL[0], &EXTERNAL_FINAL[2]);
    let full_odd = interp3_f(full_w, &EXTERNAL_INITIAL[3], &EXTERNAL_FINAL[1], &EXTERNAL_FINAL[3]);
    let full = full_round_packed_f::<16, 4>(full_round_f(openings.z, full_even), full_odd);

    let int_w: [F; 7] = [
        selectors.local[2],
        selectors.local[3],
        selectors.local[4],
        selectors.local[5],
        selectors.local[6],
        selectors.local[7],
        selectors.local[8],
    ];
    let even_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i]));
    let odd_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i + 1]));
    let int_even = qm31_m31_dot(&int_w, &even_c);
    let int_odd = qm31_m31_dot(&int_w, &odd_c);
    let internal = internal_round_f(
        internal_round_f(openings.z, int_even, &INTERNAL_SHIFTS_16),
        int_odd,
        &INTERNAL_SHIFTS_16,
    );

    let prepared_weights = [
        QPrepared::new(leading_low),
        QPrepared::new(full_low),
        QPrepared::new(internal_low),
    ];
    let prepared_block = QPrepared::new(selectors.block);

    core::array::from_fn(|group| {
        let s = 4 * group;
        let target = qm31_pack_base4(&openings.succ_z[s..s + 4]);
        let int_p = qm31_pack_base4(&internal[s..s + 4]);
        prepared_block.mul(qm31_sum_products3_prepared(
            &prepared_weights,
            &[
                target.sub(leading[group]),
                target.sub(full[group]),
                target.sub(int_p),
            ],
        ))
    })
}

// ============================================================================
// 2a. Width-24 Poseidon2 terminal in F (Plonky3 R_F=8, R_P=22 -> 15 pairs, 6 lanes)
// ============================================================================

#[inline(never)]
pub fn evaluate_poseidon24_f(
    openings: &Poseidon24OpeningsF,
    selectors: &Poseidon24SelectorsF,
) -> [F; 6] {
    // 30 rounds = 15 two-round transitions:
    // row 0: leading (external_initial[0..2]);
    // rows 1, 13, 14: interpolated full pairs (external_initial[2..4], external_final[0..4]);
    // rows 2..=12: 11 interpolated internal pairs (22 partial rounds).
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1].add(selectors.local[13]).add(selectors.local[14]);
    let mut internal_low = F::ZERO;
    let mut r = 2;
    while r <= 12 {
        internal_low = internal_low.add(selectors.local[r]);
        r += 1;
    }

    // Rate = 14 (for d = 10, c = 10)
    let mut lead_state = openings.z;
    let mut lane = 0;
    while lane < 14 {
        lead_state[lane] = lead_state[lane].add(openings.xor12_z[lane]);
        lane += 1;
    }
    external_linear_lazy_f(&mut lead_state);
    let leading = full_round_m31_packed_f::<24, 6>(
        full_round_m31_f(lead_state, &EXTERNAL_INITIAL_24[0]),
        &EXTERNAL_INITIAL_24[1],
    );

    let full_w = [selectors.local[1], selectors.local[13], selectors.local[14]];
    let full_even = interp3_f(
        full_w,
        &EXTERNAL_INITIAL_24[2],
        &EXTERNAL_FINAL_24[0],
        &EXTERNAL_FINAL_24[2],
    );
    let full_odd = interp3_f(
        full_w,
        &EXTERNAL_INITIAL_24[3],
        &EXTERNAL_FINAL_24[1],
        &EXTERNAL_FINAL_24[3],
    );
    let full = full_round_packed_f::<24, 6>(full_round_f(openings.z, full_even), full_odd);

    let int_w: [F; 11] = core::array::from_fn(|i| selectors.local[2 + i]);
    let even_c: [M31; 11] = core::array::from_fn(|i| M31(INTERNAL_24[2 * i]));
    let odd_c: [M31; 11] = core::array::from_fn(|i| M31(INTERNAL_24[2 * i + 1]));
    let int_even = qm31_m31_dot(&int_w, &even_c);
    let int_odd = qm31_m31_dot(&int_w, &odd_c);
    let internal = internal_round_f(
        internal_round_f(openings.z, int_even, &INTERNAL_SHIFTS_24),
        int_odd,
        &INTERNAL_SHIFTS_24,
    );

    let prepared_weights = [
        QPrepared::new(leading_low),
        QPrepared::new(full_low),
        QPrepared::new(internal_low),
    ];
    let prepared_block = QPrepared::new(selectors.block);

    core::array::from_fn(|group| {
        let s = 4 * group;
        let target = qm31_pack_base4(&openings.succ_z[s..s + 4]);
        let int_p = qm31_pack_base4(&internal[s..s + 4]);
        prepared_block.mul(qm31_sum_products3_prepared(
            &prepared_weights,
            &[
                target.sub(leading[group]),
                target.sub(full[group]),
                target.sub(int_p),
            ],
        ))
    })
}

// ============================================================================
// 2b. Two domain-separated width-16 Poseidon2 permutations in F (shared constants)
// ============================================================================

#[inline(never)]
pub fn evaluate_poseidon2x16_shared_f(
    openings_a: &StateOnlyPoseidonOpenings,
    openings_b: &StateOnlyPoseidonOpenings,
    selectors: &StateOnlyPoseidonSelectors,
) -> [F; 8] {
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1].add(selectors.local[9]).add(selectors.local[10]);
    let internal_low = selectors.local[2]
        .add(selectors.local[3])
        .add(selectors.local[4])
        .add(selectors.local[5])
        .add(selectors.local[6])
        .add(selectors.local[7])
        .add(selectors.local[8]);

    // Shared interpolated constants (both permutations use Plonky3 width-16 constants;
    // domain separation is injected into capacity at row 0).
    let full_w = [selectors.local[1], selectors.local[9], selectors.local[10]];
    let full_even = interp3_f(full_w, &EXTERNAL_INITIAL[2], &EXTERNAL_FINAL[0], &EXTERNAL_FINAL[2]);
    let full_odd = interp3_f(full_w, &EXTERNAL_INITIAL[3], &EXTERNAL_FINAL[1], &EXTERNAL_FINAL[3]);

    let int_w: [F; 7] = core::array::from_fn(|i| selectors.local[2 + i]);
    let even_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i]));
    let odd_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i + 1]));
    let int_even = qm31_m31_dot(&int_w, &even_c);
    let int_odd = qm31_m31_dot(&int_w, &odd_c);

    let prepared_weights = [
        QPrepared::new(leading_low),
        QPrepared::new(full_low),
        QPrepared::new(internal_low),
    ];
    let prepared_block = QPrepared::new(selectors.block);

    let mut out = [F::ZERO; 8];
    for (half, op) in [openings_a, openings_b].into_iter().enumerate() {
        let mut lead_state = op.z;
        let mut lane = 0;
        while lane < RATE {
            lead_state[lane] = lead_state[lane].add(op.xor12_z[lane]);
            lane += 1;
        }
        external_linear_lazy_f(&mut lead_state);
        let leading = full_round_m31_packed_f::<16, 4>(
            full_round_m31_f(lead_state, &EXTERNAL_INITIAL[0]),
            &EXTERNAL_INITIAL[1],
        );
        let full = full_round_packed_f::<16, 4>(full_round_f(op.z, full_even), full_odd);
        let internal = internal_round_f(
            internal_round_f(op.z, int_even, &INTERNAL_SHIFTS_16),
            int_odd,
            &INTERNAL_SHIFTS_16,
        );
        let mut group = 0;
        while group < 4 {
            let s = 4 * group;
            let target = qm31_pack_base4(&op.succ_z[s..s + 4]);
            let int_p = qm31_pack_base4(&internal[s..s + 4]);
            out[4 * half + group] = prepared_block.mul(qm31_sum_products3_prepared(
                &prepared_weights,
                &[
                    target.sub(leading[group]),
                    target.sub(full[group]),
                    target.sub(int_p),
                ],
            ));
            group += 1;
        }
    }
    out
}

// ============================================================================
// E (WideExact) width-24 and 2x width-16 Poseidon2 terminals
// ============================================================================

#[inline(always)]
fn k_limbs(v: K) -> [u32; 4] {
    [v.c0.a.0, v.c0.b.0, v.c1.a.0, v.c1.b.0]
}

#[inline(always)]
fn k_from_raw(raw: [u64; 4]) -> K {
    K {
        c0: CM31::new(M31::reduce_u62(raw[0]), M31::reduce_u62(raw[1])),
        c1: CM31::new(M31::reduce_u62(raw[2]), M31::reduce_u62(raw[3])),
    }
}

#[inline(always)]
fn e_lift(v: M31) -> E {
    E::from_qm31(K::from_cm31(CM31::from_m31(v)))
}

#[inline(always)]
fn e_pow5(v: E) -> E {
    let s = v.square();
    s.square().mul(v)
}

#[inline(never)]
fn external_linear_lazy_k24(state: &mut [K; 24]) {
    let mut g = 0;
    while g < 6 {
        let s = 4 * g;
        let inp = [
            k_limbs(state[s]),
            k_limbs(state[s + 1]),
            k_limbs(state[s + 2]),
            k_limbs(state[s + 3]),
        ];
        for o in 0..4 {
            let mut raw = [0u64; 4];
            for limb in 0..4 {
                let a = inp[0][limb] as u64;
                let b = inp[1][limb] as u64;
                let c = inp[2][limb] as u64;
                let d = inp[3][limb] as u64;
                raw[limb] = match o {
                    0 => 2 * a + 3 * b + c + d,
                    1 => a + 2 * b + 3 * c + d,
                    2 => a + b + 2 * c + 3 * d,
                    _ => 3 * a + b + c + 2 * d,
                };
            }
            state[s + o] = k_from_raw(raw);
        }
        g += 1;
    }
    let mut sums = [[0u64; 4]; 4];
    for col in 0..4 {
        for limb in 0..4 {
            let mut acc = 0u64;
            for row in 0..6 {
                acc += k_limbs(state[4 * row + col])[limb] as u64;
            }
            sums[col][limb] = acc;
        }
    }
    for idx in 0..24 {
        let l = k_limbs(state[idx]);
        let c = idx & 3;
        state[idx] = k_from_raw([
            l[0] as u64 + sums[c][0],
            l[1] as u64 + sums[c][1],
            l[2] as u64 + sums[c][2],
            l[3] as u64 + sums[c][3],
        ]);
    }
}

#[inline(never)]
fn external_linear_packed_k24(state: &[K; 24]) -> [K; 6] {
    const BOUND: u64 = 7 * P_M31 as u64;
    let mut lp = [K::ZERO; 6];
    let mut sum = K::ZERO;
    for g in 0..6 {
        let s = 4 * g;
        let inp = [
            k_limbs(state[s]),
            k_limbs(state[s + 1]),
            k_limbs(state[s + 2]),
            k_limbs(state[s + 3]),
        ];
        let mut loc = [[0u64; 4]; 4];
        for limb in 0..4 {
            let a = inp[0][limb] as u64;
            let b = inp[1][limb] as u64;
            let c = inp[2][limb] as u64;
            let d = inp[3][limb] as u64;
            loc[0][limb] = 2 * a + 3 * b + c + d;
            loc[1][limb] = a + 2 * b + 3 * c + d;
            loc[2][limb] = a + b + 2 * c + 3 * d;
            loc[3][limb] = 3 * a + b + c + 2 * d;
        }
        let packed = [
            loc[0][0] + 5 * BOUND - loc[1][1] + 2 * loc[2][2] - loc[2][3] - loc[3][2] - 2 * loc[3][3],
            loc[0][1] + loc[1][0] + loc[2][2] + 2 * loc[2][3] + 2 * loc[3][2] + BOUND - loc[3][3],
            loc[0][2] + 2 * BOUND - loc[1][3] + loc[2][0] - loc[3][1],
            loc[0][3] + loc[1][2] + loc[2][1] + loc[3][0],
        ];
        lp[g] = k_from_raw(packed);
        sum = sum.add(lp[g]);
    }
    core::array::from_fn(|g| lp[g].add(sum))
}

#[inline(never)]
fn internal_linear_lazy_k24(state: &mut [K; 24]) {
    let old0 = k_limbs(state[0]);
    let mut part = [0u64; 4];
    for lane in 1..24 {
        let l = k_limbs(state[lane]);
        for limb in 0..4 {
            part[limb] += l[limb] as u64;
        }
    }
    let full = [
        part[0] + old0[0] as u64,
        part[1] + old0[1] as u64,
        part[2] + old0[2] as u64,
        part[3] + old0[3] as u64,
    ];
    state[0] = k_from_raw([
        part[0] + P_M31 as u64 - old0[0] as u64,
        part[1] + P_M31 as u64 - old0[1] as u64,
        part[2] + P_M31 as u64 - old0[2] as u64,
        part[3] + P_M31 as u64 - old0[3] as u64,
    ]);
    for lane in 1..24 {
        let l = k_limbs(state[lane]);
        let sh = INTERNAL_SHIFTS_24[lane - 1] as u32;
        state[lane] = k_from_raw([
            full[0] + ((l[0] as u64) << sh),
            full[1] + ((l[1] as u64) << sh),
            full[2] + ((l[2] as u64) << sh),
            full[3] + ((l[3] as u64) << sh),
        ]);
    }
}

#[inline(always)]
fn linear_e24(state: &mut [E; 24], f: fn(&mut [K; 24])) {
    let mut a = state.map(|x| x.c0());
    let mut b = state.map(|x| x.c1());
    f(&mut a);
    f(&mut b);
    *state = core::array::from_fn(|i| E::new(a[i], b[i]));
}

#[inline(always)]
fn external_linear_packed_e24(state: &[E; 24]) -> [E; 6] {
    let a = external_linear_packed_k24(&state.map(|x| x.c0()));
    let b = external_linear_packed_k24(&state.map(|x| x.c1()));
    core::array::from_fn(|i| E::new(a[i], b[i]))
}

#[inline(always)]
fn interp3_k24(w: [K; 3], c0: &[u32; 24], c1: &[u32; 24], c2: &[u32; 24]) -> [K; 24] {
    let mut out = [K::ZERO; 24];
    for lane in 0..24 {
        let k0 = c0[lane] as u64;
        let k1 = c1[lane] as u64;
        let k2 = c2[lane] as u64;
        let w0 = k_limbs(w[0]);
        let w1 = k_limbs(w[1]);
        let w2 = k_limbs(w[2]);
        out[lane] = K {
            c0: CM31::new(
                M31::reduce_u64(w0[0] as u64 * k0 + w1[0] as u64 * k1 + w2[0] as u64 * k2),
                M31::reduce_u64(w0[1] as u64 * k0 + w1[1] as u64 * k1 + w2[1] as u64 * k2),
            ),
            c1: CM31::new(
                M31::reduce_u64(w0[2] as u64 * k0 + w1[2] as u64 * k1 + w2[2] as u64 * k2),
                M31::reduce_u64(w0[3] as u64 * k0 + w1[3] as u64 * k1 + w2[3] as u64 * k2),
            ),
        };
    }
    out
}

#[inline(never)]
fn interp3_e24_into(out: &mut [E; 24], w: [E; 3], c0: &[u32; 24], c1: &[u32; 24], c2: &[u32; 24]) {
    let wlo = w.map(|x| x.c0());
    let whi = w.map(|x| x.c1());
    for lane in 0..24 {
        let k0 = c0[lane] as u64;
        let k1 = c1[lane] as u64;
        let k2 = c2[lane] as u64;
        let lo = {
            let w0 = k_limbs(wlo[0]);
            let w1 = k_limbs(wlo[1]);
            let w2 = k_limbs(wlo[2]);
            K {
                c0: CM31::new(
                    M31::reduce_u64(w0[0] as u64 * k0 + w1[0] as u64 * k1 + w2[0] as u64 * k2),
                    M31::reduce_u64(w0[1] as u64 * k0 + w1[1] as u64 * k1 + w2[1] as u64 * k2),
                ),
                c1: CM31::new(
                    M31::reduce_u64(w0[2] as u64 * k0 + w1[2] as u64 * k1 + w2[2] as u64 * k2),
                    M31::reduce_u64(w0[3] as u64 * k0 + w1[3] as u64 * k1 + w2[3] as u64 * k2),
                ),
            }
        };
        let hi = {
            let w0 = k_limbs(whi[0]);
            let w1 = k_limbs(whi[1]);
            let w2 = k_limbs(whi[2]);
            K {
                c0: CM31::new(
                    M31::reduce_u64(w0[0] as u64 * k0 + w1[0] as u64 * k1 + w2[0] as u64 * k2),
                    M31::reduce_u64(w0[1] as u64 * k0 + w1[1] as u64 * k1 + w2[1] as u64 * k2),
                ),
                c1: CM31::new(
                    M31::reduce_u64(w0[2] as u64 * k0 + w1[2] as u64 * k1 + w2[2] as u64 * k2),
                    M31::reduce_u64(w0[3] as u64 * k0 + w1[3] as u64 * k1 + w2[3] as u64 * k2),
                ),
            }
        };
        out[lane] = E::new(lo, hi);
    }
}

#[inline(never)]
fn full_round_m31_e24(state: &mut [E; 24], rc: &[u32; 24]) {
    for lane in 0..24 {
        state[lane] = e_pow5(state[lane].add(e_lift(M31(rc[lane]))));
    }
    linear_e24(state, external_linear_lazy_k24);
}

#[inline(never)]
fn full_round_m31_packed_e24(state: &mut [E; 24], rc: &[u32; 24]) -> [E; 6] {
    for lane in 0..24 {
        state[lane] = e_pow5(state[lane].add(e_lift(M31(rc[lane]))));
    }
    external_linear_packed_e24(state)
}

#[inline(never)]
fn full_round_e24(state: &mut [E; 24], rc: &[E; 24]) {
    for lane in 0..24 {
        state[lane] = e_pow5(state[lane].add(rc[lane]));
    }
    linear_e24(state, external_linear_lazy_k24);
}

#[inline(never)]
fn full_round_packed_e24(state: &mut [E; 24], rc: &[E; 24]) -> [E; 6] {
    for lane in 0..24 {
        state[lane] = e_pow5(state[lane].add(rc[lane]));
    }
    external_linear_packed_e24(state)
}

#[inline(never)]
fn internal_round_e24(state: &mut [E; 24], rc: E) {
    state[0] = e_pow5(state[0].add(rc));
    linear_e24(state, internal_linear_lazy_k24);
}

#[inline(never)]
pub fn evaluate_poseidon24_e(
    openings: &Poseidon24OpeningsE,
    selectors: &Poseidon24SelectorsE,
) -> [E; 6] {
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1].add(selectors.local[13]).add(selectors.local[14]);
    let mut internal_low = E::ZERO;
    for r in 2..=12 {
        internal_low = internal_low.add(selectors.local[r]);
    }

    let mut work_v = alloc::vec![E::ZERO; 24];
    let work: &mut [E; 24] = work_v.as_mut_slice().try_into().unwrap();
    work.copy_from_slice(&openings.z);
    for lane in 0..14 {
        work[lane] = work[lane].add(openings.xor12_z[lane]);
    }
    linear_e24(work, external_linear_lazy_k24);
    full_round_m31_e24(work, &EXTERNAL_INITIAL_24[0]);
    let leading = full_round_m31_packed_e24(work, &EXTERNAL_INITIAL_24[1]);

    let full_w = [selectors.local[1], selectors.local[13], selectors.local[14]];
    let mut rc_v = alloc::vec![E::ZERO; 24];
    let full_rc: &mut [E; 24] = rc_v.as_mut_slice().try_into().unwrap();
    interp3_e24_into(
        full_rc,
        full_w,
        &EXTERNAL_INITIAL_24[2],
        &EXTERNAL_FINAL_24[0],
        &EXTERNAL_FINAL_24[2],
    );
    work.copy_from_slice(&openings.z);
    full_round_e24(work, full_rc);
    interp3_e24_into(
        full_rc,
        full_w,
        &EXTERNAL_INITIAL_24[3],
        &EXTERNAL_FINAL_24[1],
        &EXTERNAL_FINAL_24[3],
    );
    let full = full_round_packed_e24(work, full_rc);

    let int_w: [E; 11] = core::array::from_fn(|i| selectors.local[2 + i]);
    let even_c: [M31; 11] = core::array::from_fn(|i| M31(INTERNAL_24[2 * i]));
    let odd_c: [M31; 11] = core::array::from_fn(|i| M31(INTERNAL_24[2 * i + 1]));
    let int_even = e_m31_dot(&int_w, &even_c);
    let int_odd = e_m31_dot(&int_w, &odd_c);
    work.copy_from_slice(&openings.z);
    internal_round_e24(work, int_even);
    internal_round_e24(work, int_odd);

    let prepared_weights = [
        EPrepared::new(leading_low),
        EPrepared::new(full_low),
        EPrepared::new(internal_low),
    ];
    let prepared_block = EPrepared::new(selectors.block);

    core::array::from_fn(|group| {
        let s = 4 * group;
        let target = e_pack_base4(&openings.succ_z[s..s + 4]);
        let int_p = e_pack_base4(&work[s..s + 4]);
        prepared_block.mul(e_sum3_prepared(
            &prepared_weights,
            &[
                target.sub(leading[group]),
                target.sub(full[group]),
                target.sub(int_p),
            ],
        ))
    })
}

/// Two domain-separated width-16 Poseidon2 permutations in E with shared constant interpolation.
#[inline(never)]
pub fn evaluate_poseidon2x16_shared_e(
    openings_a: &super::point_poseidon::StateOnlyPoseidonOpenings,
    openings_b: &super::point_poseidon::StateOnlyPoseidonOpenings,
    selectors: &super::point_poseidon::StateOnlyPoseidonSelectors,
) -> [E; 8] {
    use crate::state_only_poseidon::{
        external_linear_lazy as ext_k16, external_linear_packed as ext_pack_k16,
        internal_linear_lazy as int_k16, interpolate_three_constant_columns as interp_k16,
    };
    let lin16 = |state: &mut [E; 16], f: fn(&mut [K; 16])| {
        let mut a = state.map(|x| x.c0());
        let mut b = state.map(|x| x.c1());
        f(&mut a);
        f(&mut b);
        *state = core::array::from_fn(|i| E::new(a[i], b[i]));
    };
    let ext_pack_e16 = |state: &[E; 16]| -> [E; 4] {
        let a = ext_pack_k16(state.map(|x| x.c0()));
        let b = ext_pack_k16(state.map(|x| x.c1()));
        core::array::from_fn(|i| E::new(a[i], b[i]))
    };
    let leading_low = selectors.local[0];
    let full_low = selectors.local[1].add(selectors.local[9]).add(selectors.local[10]);
    let internal_low = selectors.local[2]
        .add(selectors.local[3])
        .add(selectors.local[4])
        .add(selectors.local[5])
        .add(selectors.local[6])
        .add(selectors.local[7])
        .add(selectors.local[8]);

    let full_w = [selectors.local[1], selectors.local[9], selectors.local[10]];
    let full_even = alloc::boxed::Box::new({
        let lo = interp_k16(full_w.map(|x| x.c0()), EXTERNAL_INITIAL[2], EXTERNAL_FINAL[0], EXTERNAL_FINAL[2]);
        let hi = interp_k16(full_w.map(|x| x.c1()), EXTERNAL_INITIAL[2], EXTERNAL_FINAL[0], EXTERNAL_FINAL[2]);
        core::array::from_fn::<_, 16, _>(|i| E::new(lo[i], hi[i]))
    });
    let full_odd = alloc::boxed::Box::new({
        let lo = interp_k16(full_w.map(|x| x.c0()), EXTERNAL_INITIAL[3], EXTERNAL_FINAL[1], EXTERNAL_FINAL[3]);
        let hi = interp_k16(full_w.map(|x| x.c1()), EXTERNAL_INITIAL[3], EXTERNAL_FINAL[1], EXTERNAL_FINAL[3]);
        core::array::from_fn::<_, 16, _>(|i| E::new(lo[i], hi[i]))
    });
    let int_w: [E; 7] = core::array::from_fn(|i| selectors.local[2 + i]);
    let even_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i]));
    let odd_c: [M31; 7] = core::array::from_fn(|i| M31(INTERNAL[2 * i + 1]));
    let int_even = e_m31_dot(&int_w, &even_c);
    let int_odd = e_m31_dot(&int_w, &odd_c);

    let prepared_weights = [
        EPrepared::new(leading_low),
        EPrepared::new(full_low),
        EPrepared::new(internal_low),
    ];
    let prepared_block = EPrepared::new(selectors.block);

    let mut work = alloc::boxed::Box::new([E::ZERO; 16]);
    let mut out = [E::ZERO; 8];
    for (half, op) in [openings_a, openings_b].into_iter().enumerate() {
        *work = op.z;
        for lane in 0..RATE {
            work[lane] = work[lane].add(op.xor12_z[lane]);
        }
        lin16(&mut work, ext_k16);
        for lane in 0..16 {
            work[lane] = e_pow5(work[lane].add(e_lift(M31(EXTERNAL_INITIAL[0][lane]))));
        }
        lin16(&mut work, ext_k16);
        for lane in 0..16 {
            work[lane] = e_pow5(work[lane].add(e_lift(M31(EXTERNAL_INITIAL[1][lane]))));
        }
        let leading = ext_pack_e16(&work);

        *work = op.z;
        for lane in 0..16 {
            work[lane] = e_pow5(work[lane].add(full_even[lane]));
        }
        lin16(&mut work, ext_k16);
        for lane in 0..16 {
            work[lane] = e_pow5(work[lane].add(full_odd[lane]));
        }
        let full = ext_pack_e16(&work);

        *work = op.z;
        work[0] = e_pow5(work[0].add(int_even));
        lin16(&mut work, int_k16);
        work[0] = e_pow5(work[0].add(int_odd));
        lin16(&mut work, int_k16);

        for group in 0..4 {
            let s = 4 * group;
            let target = e_pack_base4(&op.succ_z[s..s + 4]);
            let int_p = e_pack_base4(&work[s..s + 4]);
            out[4 * half + group] = prepared_block.mul(e_sum3_prepared(
                &prepared_weights,
                &[
                    target.sub(leading[group]),
                    target.sub(full[group]),
                    target.sub(int_p),
                ],
            ));
        }
    }
    out
}

pub fn successor_point_f(point: &[F; 10]) -> [F; 10] {
    let mut successor = *point;
    let mut carry = F::ONE;
    let mut coord = 10;
    while coord > 0 {
        coord -= 1;
        let bit = point[coord];
        let bc = bit.mul(carry);
        successor[coord] = bit.add(carry).sub(bc.add(bc));
        carry = bc;
    }
    successor
}

pub fn xor12_point_f(point: &[F; 10]) -> [F; 10] {
    let mut shifted = *point;
    shifted[7] = F::ONE.sub(shifted[7]);
    shifted[6] = F::ONE.sub(shifted[6]);
    shifted
}

pub fn permute16_kat_f() -> [F; 16] {
    let mut st: [F; 16] = core::array::from_fn(|i| F::from_m31(M31(i as u32)));
    external_linear_lazy_f(&mut st);
    for r in 0..4 {
        for l in 0..16 { st[l] = st[l].add_m31(EXTERNAL_INITIAL[r][l]).pow5(); }
        external_linear_lazy_f(&mut st);
    }
    for r in 0..14 {
        st[0] = st[0].add_m31(INTERNAL[r]).pow5();
        internal_linear_lazy_f(&mut st, &INTERNAL_SHIFTS_16);
    }
    for r in 0..4 {
        for l in 0..16 { st[l] = st[l].add_m31(EXTERNAL_FINAL[r][l]).pow5(); }
        external_linear_lazy_f(&mut st);
    }
    st
}
'''

QUINT_WEIGHTS_HORNER_RS = r'''#![allow(dead_code, unused_imports)]
//! Final opening weights (2-OOD and 3-OOD in F) and 10-round Horner evaluation in F,
//! mirroring `weights.rs` (after `fix_ood.py` + `fix_mask.py`) and `point_verify.rs`.

use alloc::vec::Vec;
use super::quint_field::{red_u64, Quintic as F, M31, P_U32};
use super::quint_poseidon::{successor_point_f, xor12_point_f};

pub const QUARTER: M31 = M31(536_870_912);
pub const PERM: [usize; 4] = [0, 3, 2, 1];
pub const TAU: [usize; 5] = [0, 4, 3, 2, 1];

const S2_INACTIVE_GROUPS: [u8; 64] = [
    0, 1, 2, 3, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 4, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7,
    4, 7, 7, 7, 7, 4, 5, 5, 5, 4, 5, 5, 5, 8, 9, 10, 8, 11, 2, 2, 10, 4, 5, 5, 6, 4, 5, 5, 6, 7,
    7, 7, 7,
];

#[derive(Clone, Copy)]
pub struct QuinticCirclePoint {
    pub x: F,
    pub y: F,
}

#[inline(always)]
fn double_x_f(x: F) -> F {
    let s = x.square();
    s.add(s).sub(F::ONE)
}

#[inline(always)]
fn powers_f<const N: usize>(x: F) -> [F; N] {
    let mut out = [F::ZERO; N];
    let mut p = F::ONE;
    let mut i = 0;
    while i < N {
        out[i] = p;
        i += 1;
        if i == N {
            return out;
        }
        p = if i == 1 { x } else { p.mul(x) };
    }
    out
}

fn inactive_groups_f(eq: &[F; 64]) -> [F; 12] {
    let mut groups = [F::ZERO; 12];
    let mut j = 0;
    while j < 64 {
        let g = S2_INACTIVE_GROUPS[j] as usize;
        groups[g] = groups[g].add(eq[j]);
        j += 1;
    }
    groups
}

fn inactive_tensor_f(ap0: &[F; 4], ap1: &[F; 4], groups: &[F; 12]) -> F {
    let s0 = groups[0].add(groups[1]);
    let s1 = s0.add(groups[4]);
    let s2 = s1.add(groups[5]);
    let s3 = s2.add(groups[6]);
    let s4 = s3.add(groups[7]);
    let s5 = groups[4].add(groups[5]);
    let s6 = s5.add(groups[6]);
    let s7 = s6.add(groups[7]);
    let s8 = groups[1].add(groups[3]);
    let s9 = s8.add(groups[4]);
    let s10 = s9.add(groups[5]);
    let s11 = s10.add(groups[6]);
    let s12 = s11.add(groups[7]);
    let s13 = s12.add(groups[10]);
    let s14 = groups[2].add(groups[4]);
    let s15 = s14.add(groups[5]);
    let s16 = s15.add(groups[6]);
    let s17 = s16.add(groups[7]);
    let s18 = s7.add(groups[11]);
    let s19 = s7.add(groups[9]);
    let s20 = groups[1].add(groups[2]);
    let s21 = s20.add(groups[3]);
    let s22 = s21.add(groups[4]);
    let s23 = s22.add(groups[7]);
    let s24 = s23.add(groups[8]);
    let s25 = s24.add(groups[9]);
    let s26 = s25.add(groups[10]);
    let s27 = s0.add(groups[2]);
    let s28 = s27.add(groups[6]);
    let s29 = s28.add(groups[7]);
    let s30 = s29.add(groups[8]);
    let s31 = s30.add(groups[9]);
    let s32 = s31.add(groups[10]);
    let s33 = s32.add(groups[11]);
    let s34 = ap0[PERM[1]].add(ap0[PERM[2]]);
    let s35 = s34.add(ap0[PERM[3]]);
    let s36 = s4.add(s7.mul(s35));
    let s37 = ap0[PERM[0]].add(ap0[PERM[1]]);
    let s38 = s7.mul(s37).add(s13.mul(ap0[PERM[2]]));
    let s39 = s38.add(s17.mul(ap0[PERM[3]]));
    let s40 = s18.add(s7.mul(s35));
    let s41 = s7.add(s19.mul(ap0[PERM[1]]));
    let s42 = s41.add(s26.mul(ap0[PERM[2]]));
    let s43 = s42.add(s33.mul(ap0[PERM[3]]));
    let s44 = s36.add(s39.mul(ap1[PERM[1]]));
    let s45 = s44.add(s40.mul(ap1[PERM[2]]));
    let s46 = s45.add(s43.mul(ap1[PERM[3]]));
    s46.mul_m31(QUARTER.mul(QUARTER))
}

#[inline(never)]
fn point_mask_weight_f(a: &[F; 4], b: &[F; 4], point: &[F; 10], eq: &[F; 64]) -> F {
    let mut sum = F::ZERO;
    let mut i = 0;
    while i < 10 {
        let x = point[i];
        let x2 = x.square();
        let x4 = x2.square();
        let x8 = x4.square();
        let first = a[PERM[0]].add(a[PERM[1]].mul(x));
        let low = first.add(a[PERM[2]].add(a[PERM[3]].mul(x)).mul(x2));
        let high = b[PERM[0]].add(b[PERM[1]].mul(x4)).add(b[PERM[2]].mul(x8));
        let x12 = x4.mul(x8);
        let block = low.mul(high).add(first.mul(b[PERM[3]]).mul(x12));
        let slot = if i < 8 { 4 + 2 * i } else { 44 + 2 * i };
        let pair = eq[slot].add(eq[slot + 1].mul(x12.mul(x2)));
        sum = sum.add(block.mul(pair));
        i += 1;
    }
    // Native single F-valued mask column D needs no split-K extra term; see QUINTIC.md Section 3.
    sum.mul_m31(QUARTER.mul(QUARTER))
}

pub struct PointWeightsF<const OOD: usize> {
    wide_factors: Vec<F>,
    points: [[F; 10]; 3],
}

impl<const OOD: usize> PointWeightsF<OOD> {
    #[inline(never)]
    pub fn new(alpha: [F; 10], z: &[QuinticCirclePoint; OOD]) -> Self {
        let mut wide_factors = alloc::vec![F::ZERO; 20 * OOD];
        let mut k = 0;
        while k < OOD {
            let base = 20 * k;
            wide_factors[base] = F::ONE;
            wide_factors[base + 1] = z[k].y;
            wide_factors[base + 2] = z[k].x;
            wide_factors[base + 3] = z[k].x.mul(z[k].y);
            let mut x = double_x_f(z[k].x);
            let mut d = 1;
            while d < 5 {
                let y = double_x_f(x);
                let off = base + 4 * d;
                wide_factors[off] = F::ONE;
                wide_factors[off + 1] = x;
                wide_factors[off + 2] = y;
                wide_factors[off + 3] = x.mul(y);
                x = double_x_f(y);
                d += 1;
            }
            k += 1;
        }
        Self {
            wide_factors,
            points: [alpha, successor_point_f(&alpha), xor12_point_f(&alpha)],
        }
    }

    #[inline(never)]
    pub fn at_table(
        &self,
        fold: [F; 2],
        kappa: F,
        r: [F; 6],
        eq: &[F; 64],
        digits: &[[F; 4]; 3],
    ) -> F {
        let a = powers_f::<4>(fold[0]);
        let b = powers_f::<4>(fold[1]);
        let mut parts = [F::ZERO; 8];
        parts[0] = inactive_tensor_f(&a, &b, &inactive_groups_f(eq));
        parts[4] = point_mask_weight_f(&a, &b, &self.points[0], eq);
        let mut k = 0;
        while k < OOD {
            let base = 20 * k;
            let s0 = a[PERM[0]]
                .add(a[PERM[1]].mul(self.wide_factors[base + 1]))
                .add(a[PERM[2]].mul(self.wide_factors[base + 2]))
                .add(a[PERM[3]].mul(self.wide_factors[base + 3]))
                .mul_m31(QUARTER);
            let s1 = b[PERM[0]]
                .add(b[PERM[1]].mul(self.wide_factors[base + 5]))
                .add(b[PERM[2]].mul(self.wide_factors[base + 6]))
                .add(b[PERM[3]].mul(self.wide_factors[base + 7]))
                .mul_m31(QUARTER);
            let mut prod = s0.mul(s1);
            let mut d = 0;
            while d < 3 {
                let off = base + 4 * (d + 2);
                let dot = digits[d][0]
                    .add(digits[d][1].mul(self.wide_factors[off + 1]))
                    .add(digits[d][2].mul(self.wide_factors[off + 2]))
                    .add(digits[d][3].mul(self.wide_factors[off + 3]));
                prod = prod.mul(dot);
                d += 1;
            }
            parts[5 + k] = prod;
            k += 1;
        }
        let scale = |q: &[F; 10], d: usize, p: &[F; 4]| -> F {
            let x = q[9 - 2 * TAU[d]];
            let y = q[8 - 2 * TAU[d]];
            let lo = F::ONE.add(x.mul(p[3].sub(F::ONE)));
            let hi = p[2].add(x.mul(p[1].sub(p[2])));
            lo.add(y.mul(hi.sub(lo))).mul_m31(QUARTER)
        };
        let factors = r.map(|t| t.add(t).sub(F::ONE));
        let mut k = 0;
        while k < 2 {
            let q = &self.points[k];
            let mut product = scale(q, 0, &a).mul(scale(q, 1, &b));
            let mut flipped = F::ZERO;
            let mut i = 0;
            while i < 6 {
                let x = q[9 - 2 * TAU[2 + i / 2] - i % 2];
                let weight = F::ONE.sub(r[i]).add(x.mul(factors[i]));
                if k == 0 && i >= 4 {
                    if i == 4 {
                        flipped = product;
                    }
                    flipped = flipped.mul(F::ONE.sub(weight));
                }
                product = product.mul(weight);
                i += 1;
            }
            parts[1 + k] = product;
            if k == 0 {
                parts[3] = flipped;
            }
            k += 1;
        }
        let total_kinds = 5 + OOD;
        let mut sum = parts[total_kinds - 1];
        let mut kind = total_kinds - 1;
        while kind > 0 {
            kind -= 1;
            sum = sum.mul(kappa).add(parts[kind]);
        }
        sum
    }
}

/// One quintic sumcheck round: decode 28 F-elements (560 bytes), check boundary sum,
/// evaluate degree-27 polynomial at `alpha` via fused Horner multiply-add in u64 registers
/// (mirroring `point_verify.rs::wide_round` + `horner_k`).
#[inline(never)]
pub fn wide_round_f(bytes: &[u8], running: F, alpha: F) -> Result<F, u8> {
    use super::quint_field::{fold_m31, red1, P_U64};
    let mut p = [[0u64; 5]; 28];
    let mut sums = [0u64; 5];
    for (i, b) in bytes.chunks_exact(20).enumerate() {
        let l0 = u32::from_le_bytes(b[0..4].try_into().unwrap()) as u64;
        let l1 = u32::from_le_bytes(b[4..8].try_into().unwrap()) as u64;
        let l2 = u32::from_le_bytes(b[8..12].try_into().unwrap()) as u64;
        let l3 = u32::from_le_bytes(b[12..16].try_into().unwrap()) as u64;
        let l4 = u32::from_le_bytes(b[16..20].try_into().unwrap()) as u64;
        p[i] = [l0, l1, l2, l3, l4];
        sums[0] += l0;
        sums[1] += l1;
        sums[2] += l2;
        sums[3] += l3;
        sums[4] += l4;
    }
    let mut k = 0;
    while k < 5 {
        if red_u64(sums[k] + p[0][k]) != running.0[k] {
            return Err(1);
        }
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
        let _ = P_U64;
        a = [
            red1(c0 + 6 * c5 + pj[0]) as u64,
            red1(c1 + c5 + 6 * c6 + pj[1]) as u64,
            red1(c2 + c6 + 6 * c7 + pj[2]) as u64,
            red1(c3 + c7 + 6 * c8 + pj[3]) as u64,
            red1(c4 + c8 + pj[4]) as u64,
        ];
    }
    F::from_limbs([a[0] as u32, a[1] as u32, a[2] as u32, a[3] as u32, a[4] as u32]).ok_or(2)
}

/// Evaluate `equality_value` + `mu` + `mask` combination in F (between mark 105 and mark 12).
#[inline(never)]
pub fn terminal_finish_f(
    z: &[F; 10],
    alpha: &[F; 10],
    composition: F,
    mu: F,
    eta: F,
    active: F,
    h: F,
    mask: F,
) -> F {
    let mut eq = {
        let ab = z[0].mul(alpha[0]);
        F::ONE.sub(z[0]).sub(alpha[0]).add(ab).add(ab)
    };
    let mut i = 1;
    while i < 10 {
        let ab = z[i].mul(alpha[i]);
        let fac = F::ONE.sub(z[i]).sub(alpha[i]).add(ab).add(ab);
        eq = eq.mul(fac);
        i += 1;
    }
    let coeff = mu.add(mu.square().mul(F::ONE.sub(active)));
    let terminal = eq.mul(composition).add(coeff.mul(h));
    mask.add(eta.mul(terminal))
}
'''


def port_copy_and_terminal(pool_v1: Path) -> None:
    """Create quint_copy.rs and quint_terminal.rs directly from OPENING2 point_copy.rs and point_terminal.rs."""
    # 1. quint_copy.rs from point_copy.rs
    copy_src = (pool_v1 / "point_copy.rs").read_text()
    copy_src = copy_src.replace("use super::point_field::*;", "use super::quint_field::*;")
    copy_src = copy_src.replace(
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_qm31(K::from_cm31(CM31::from_m31(value)))\n}",
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_m31(value)\n}",
    )
    # Remove test modules (which reference QM31 struct literals {c0, c1}).
    test_pos = copy_src.index("#[cfg(test)]\nmod tests {")
    tail_pos = copy_src.index("#[cfg(feature = \"pool-v1-pair-forest-copy-selector-tensor-basis-audit\")]\n#[inline(never)]\nfn prepare_both(")
    copy_src = copy_src[:test_pos] + copy_src[tail_pos:]
    # Expose Selectors and both evaluators as pub for diagnostic benchmarking.
    copy_src = copy_src.replace("pub(crate) struct Selectors", "pub struct Selectors")
    copy_src = copy_src.replace("pub(crate) high:", "pub high:")
    copy_src = copy_src.replace("pub(crate) low:", "pub low:")
    copy_src = copy_src.replace("pub(crate) fn boxed_at_point", "pub fn boxed_at_point")
    copy_src = copy_src.replace("pub(crate) fn row(", "pub fn row(")
    copy_src = copy_src.replace("pub(crate) fn evaluate_both", "pub fn evaluate_both")
    copy_src = copy_src.replace("pub(crate) fn evaluate_with_selectors", "pub fn evaluate_with_selectors")
    (pool_v1 / "quint_copy.rs").write_text(copy_src)

    # 2. quint_terminal.rs from point_terminal.rs
    term_src = (pool_v1 / "point_terminal.rs").read_text()
    term_src = term_src.replace("pool_v1::point_poseidon::", "pool_v1::quint_poseidon::")
    term_src = term_src.replace("point_copy::", "quint_copy::")
    term_src = term_src.replace("super::point_copy::", "super::quint_copy::")
    term_src = term_src.replace("use super::point_field::*;", "use super::quint_field::*;")
    term_src = term_src.replace(
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_qm31(K::from_cm31(CM31::from_m31(value)))\n}",
        "fn lift_m31(value: M31) -> QM31 {\n    QM31::from_m31(value)\n}",
    )
    # Remove impl Public<'_> and opening2_algebra_check at the bottom, replace with clean diagnostic entrypoints.
    end_pos = term_src.index("use super::quint_field::*;")
    # Also remove `aspis_core::field::WideExact` return type in composition_pair.
    head = term_src[:end_pos].replace("aspis_core::field::WideExact,", "QM31,")
    # Preserve path_packed and occupancy_packed from bottom.
    pp_pos = term_src.index("#[inline(never)]\nfn path_packed(")
    chk_pos = term_src.index("#[cfg(not(target_os=\"solana\"))]\npub fn opening2_algebra_check()")
    packed_helpers = term_src[pp_pos:chk_pos]

    exports = r'''
use super::quint_field::*;

pub fn bench_selectors(point: &[QM31; 10]) -> alloc::boxed::Box<Selectors> {
    Selectors::boxed_at_point(point)
}

#[inline(never)]
pub fn bench_poseidon16(
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; 4] {
    evaluate_state_only_poseidon_oracle_projected(openings, &poseidon_selectors(selectors))
}

#[inline(never)]
pub fn bench_payment(
    public: &PoolV1WithdrawalPublicV1,
    transition: &PoolV1PairLatePublicStatementV1,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; 24] {
    let sem = withdrawal_public(public, transition);
    semantic_packed(sem, openings, selectors)
}

#[inline(never)]
pub fn bench_copy_two(
    openings: &[QM31; 16],
    helpers: [QM31; 2],
    selectors: &Selectors,
    lambdas: [QM31; 2],
    chis: [QM31; 2],
    append_index: u64,
) -> ([QM31; 2], QM31) {
    super::quint_copy::evaluate_both(
        openings,
        helpers,
        selectors,
        lambdas,
        chis,
        append_index,
        PoolV1PairForestCompiledVariantV1::Withdrawal,
    )
}

#[inline(never)]
pub fn bench_copy_one(
    openings: &[QM31; 16],
    helper: QM31,
    selectors: &Selectors,
    lambda: QM31,
    chi: QM31,
    append_index: u64,
) -> (QM31, QM31) {
    let r = super::quint_copy::evaluate_with_selectors(
        openings,
        helper,
        selectors,
        lambda,
        chi,
        append_index,
        PoolV1PairForestCompiledVariantV1::Withdrawal,
    );
    (r.residual, r.active)
}

#[inline(never)]
pub fn bench_combine_two(
    poseidon: &[QM31; 4],
    semantic: &[QM31; 24],
    mut composition: QM31,
    mut high: QM31,
    theta: QM31,
    other: QM31,
) -> QM31 {
    let prepared_theta = PreparedQm31Multiplier::new(theta);
    let second = PreparedQm31Multiplier::new(other);
    let mut index = semantic.len();
    while index > 0 {
        index -= 1;
        composition = prepared_theta.mul(composition).add(semantic[index]);
        high = second.mul(high).add(semantic[index]);
    }
    let mut index = poseidon.len();
    while index > 0 {
        index -= 1;
        composition = prepared_theta.mul(composition).add(poseidon[index]);
        high = second.mul(high).add(poseidon[index]);
    }
    composition.add(QM31::V.mul(high))
}

#[inline(never)]
pub fn bench_combine_one(
    poseidon: &[QM31; 4],
    semantic: &[QM31; 24],
    mut composition: QM31,
    theta: QM31,
) -> QM31 {
    let prepared_theta = PreparedQm31Multiplier::new(theta);
    let mut index = semantic.len();
    while index > 0 {
        index -= 1;
        composition = prepared_theta.mul(composition).add(semantic[index]);
    }
    let mut index = poseidon.len();
    while index > 0 {
        index -= 1;
        composition = prepared_theta.mul(composition).add(poseidon[index]);
    }
    composition
}
'''
    (pool_v1 / "quint_terminal.rs").write_text(head + packed_helpers + exports)

    # Also add pub E benchmark wrappers to point_terminal.rs so Mode 3 can run E controls
    # on the exact same inputs without altering existing behavior!
    pt_path = pool_v1 / "point_terminal.rs"
    pt_src = pt_path.read_text()
    if "pub fn bench_e_selectors" not in pt_src:
        pt_extra = r'''
pub fn bench_e_selectors(point: &[QM31; 10]) -> alloc::boxed::Box<Selectors> {
    Selectors::boxed_at_point(point)
}
#[inline(never)]
pub fn bench_e_poseidon16(
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; 4] {
    evaluate_state_only_poseidon_oracle_projected(openings, &poseidon_selectors(selectors))
}
#[inline(never)]
pub fn bench_e_payment(
    public: &PoolV1WithdrawalPublicV1,
    transition: &PoolV1PairLatePublicStatementV1,
    openings: &StateOnlyPoseidonOpenings,
    selectors: &Selectors,
) -> [QM31; 24] {
    let sem = withdrawal_public(public, transition);
    semantic_packed(sem, openings, selectors)
}
#[inline(never)]
pub fn bench_e_copy_two(
    openings: &[QM31; 16],
    helpers: [QM31; 2],
    selectors: &Selectors,
    lambdas: [QM31; 2],
    chis: [QM31; 2],
    append_index: u64,
) -> ([QM31; 2], QM31) {
    super::point_copy::evaluate_both(
        openings,
        helpers,
        selectors,
        lambdas,
        chis,
        append_index,
        PoolV1PairForestCompiledVariantV1::Withdrawal,
    )
}
#[inline(never)]
pub fn bench_e_combine_two(
    poseidon: &[QM31; 4],
    semantic: &[QM31; 24],
    mut composition: QM31,
    mut high: QM31,
    theta: QM31,
    other: QM31,
) -> QM31 {
    let prepared_theta = PreparedQm31Multiplier::new(theta);
    let second = PreparedQm31Multiplier::new(other);
    let mut index = semantic.len();
    while index > 0 {
        index -= 1;
        composition = prepared_theta.mul(composition).add(semantic[index]);
        high = second.mul(high).add(semantic[index]);
    }
    let mut index = poseidon.len();
    while index > 0 {
        index -= 1;
        composition = prepared_theta.mul(composition).add(poseidon[index]);
        high = second.mul(high).add(poseidon[index]);
    }
    composition.add(QM31::V.mul(high))
}
'''
        pt_path.write_text(pt_src + pt_extra)

    # Make point_copy::Selectors pub for bench_e_selectors return type.
    pc_path = pool_v1 / "point_copy.rs"
    pc_src = pc_path.read_text()
    pc_src = pc_src.replace("pub(crate) struct Selectors", "pub struct Selectors")
    pc_src = pc_src.replace("pub(crate) high:", "pub high:")
    pc_src = pc_src.replace("pub(crate) low:", "pub low:")
    pc_path.write_text(pc_src)


DIAG_LIB_RS = r'''#![allow(dead_code, unused_imports)]
extern crate alloc;

use alloc::boxed::Box;
use aspis_core::field::{CM31, M31, QM31 as K, WideExact as E, P};
use aspis_statement::pool_v1::{
    pair_terminal::PoolV1PairVerifiedAfterstateV1,
    pair_tree_profile::{PoolV1PairLatePublicStatementV1, PoolV1PairLiveSnapshotV1},
    payment_relation::PoolV1WithdrawalPublicV1,
    point_poseidon as ep, point_terminal as et,
    quint_field::{
        qm31_pack_base4 as pack4_f, DenseDot as DenseDotF, Quintic as F, ScalarDot as ScalarDotF,
    },
    quint_poseidon as qp, quint_terminal as qt, quint_weights as qw,
};
use solana_program::{account_info::AccountInfo, entrypoint::ProgramResult, pubkey::Pubkey};

solana_program::entrypoint!(entry);

#[inline(never)]
fn mark(id: u64) {
    solana_program::log::sol_log_64(0x5155_494e, id, 0, 0, 0);
    solana_program::log::sol_log_compute_units();
}

struct Rng(u64);
impl Rng {
    #[inline(always)]
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    #[inline(always)]
    fn m31(&mut self) -> u32 {
        (self.next() % (P as u64)) as u32
    }
    #[inline(always)]
    fn f(&mut self) -> F {
        F([self.m31(), self.m31(), self.m31(), self.m31(), self.m31()])
    }
    #[inline(always)]
    fn e(&mut self) -> E {
        E::from_limbs([
            self.m31(), self.m31(), self.m31(), self.m31(),
            self.m31(), self.m31(), self.m31(), self.m31(),
        ])
        .unwrap()
    }
    #[inline(always)]
    fn e_five(&mut self) -> E {
        let a = self.m31() & 0x1fff_ffff;
        let b = (self.m31() & 0x3fff_ffff) + 0x2000_0000;
        let z = self.m31();
        let w = self.m31();
        let c = self.m31() & 0x1fff_ffff;
        E::from_limbs([a, b, z, w, c, 0, 0, 0]).unwrap()
    }
    #[inline(always)]
    fn k_in_e(&mut self) -> E {
        E::from_limbs([self.m31(), self.m31(), self.m31(), self.m31(), 0, 0, 0, 0]).unwrap()
    }
}

#[inline(never)]
fn make_public_boxed(rng: &mut Rng) -> (Box<PoolV1WithdrawalPublicV1>, alloc::vec::Vec<PoolV1PairLatePublicStatementV1>) {
    let mut dig = || core::array::from_fn(|_| M31(rng.m31()));
    let public = Box::new(PoolV1WithdrawalPublicV1 {
        fee_amount: 37,
        fee_payout_token_account: [9; 32],
        delivery_digest: [0; 32],
        pool: [1; 32],
        deployment_domain: [5; 32],
        anchor_sequence: 0,
        anchor_root: dig(),
        nullifier: dig(),
        asset_id: M31(42),
        amount: 250,
        destination_token_account: [6; 32],
        change_commitment: dig(),
    });
    let mut transition = alloc::vec![PoolV1PairLatePublicStatementV1 {
        live_snapshot: PoolV1PairLiveSnapshotV1 {
            pool: [1; 32],
            deployment_domain: [5; 32],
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
    }];
    transition[0].live_snapshot.current_root = dig();
    transition[0].candidate_afterstate.next_root = dig();
    for i in 0..20 {
        transition[0].live_snapshot.frontier[i] = dig();
        transition[0].candidate_afterstate.next_frontier[i] = dig();
    }
    (public, transition)
}

#[inline(never)]
fn fill_op16_f(rng: &mut Rng) -> alloc::vec::Vec<qp::StateOnlyPoseidonOpenings> {
    let mut v = alloc::vec![qp::StateOnlyPoseidonOpenings { z: [F::ZERO; 16], succ_z: [F::ZERO; 16], xor12_z: [F::ZERO; 16] }];
    for i in 0..16 {
        v[0].z[i] = rng.f();
        v[0].succ_z[i] = rng.f();
        v[0].xor12_z[i] = rng.f();
    }
    v
}

#[inline(never)]
fn fill_op24_f(rng: &mut Rng) -> alloc::vec::Vec<qp::Poseidon24OpeningsF> {
    let mut v = alloc::vec![qp::Poseidon24OpeningsF { z: [F::ZERO; 24], succ_z: [F::ZERO; 24], xor12_z: [F::ZERO; 24] }];
    for i in 0..24 {
        v[0].z[i] = rng.f();
        v[0].succ_z[i] = rng.f();
        v[0].xor12_z[i] = rng.f();
    }
    v
}

#[inline(never)]
fn fill_op16_e(rng: &mut Rng) -> alloc::vec::Vec<ep::StateOnlyPoseidonOpenings> {
    let mut v = alloc::vec![ep::StateOnlyPoseidonOpenings { z: [E::ZERO; 16], succ_z: [E::ZERO; 16], xor12_z: [E::ZERO; 16] }];
    for i in 0..16 {
        v[0].z[i] = rng.e();
        v[0].succ_z[i] = rng.e();
        v[0].xor12_z[i] = rng.e();
    }
    v
}

#[inline(never)]
fn fill_op24_e(rng: &mut Rng) -> alloc::vec::Vec<qp::Poseidon24OpeningsE> {
    let mut v = alloc::vec![qp::Poseidon24OpeningsE { z: [E::ZERO; 24], succ_z: [E::ZERO; 24], xor12_z: [E::ZERO; 24] }];
    for i in 0..24 {
        v[0].z[i] = rng.e();
        v[0].succ_z[i] = rng.e();
        v[0].xor12_z[i] = rng.e();
    }
    v
}

#[inline(never)]
fn build_rounds_f(rng: &mut Rng, alpha: &[F; 10], init_running: F) -> alloc::vec::Vec<u8> {
    let mut round_buf = alloc::vec![0u8; 10 * 560];
    let mut run = init_running;
    let inv2 = M31(1_073_741_824);
    for rd in 0..10 {
        let mut coeffs = [F::ZERO; 28];
        let mut sum_hi = F::ZERO;
        for i in 1..28 {
            coeffs[i] = rng.f();
            sum_hi = sum_hi.add(coeffs[i]);
        }
        coeffs[0] = run.sub(sum_hi).mul_m31(inv2);
        let base = rd * 560;
        for i in 0..28 {
            for l in 0..5 {
                let b = coeffs[i].0[l].to_le_bytes();
                round_buf[base + 20 * i + 4 * l..base + 20 * i + 4 * l + 4].copy_from_slice(&b);
            }
        }
        let mut acc = coeffs[27];
        for j in (0..27).rev() {
            acc = acc.mul_add(alpha[rd], coeffs[j]);
        }
        run = acc;
    }
    round_buf
}

#[inline(never)]
fn run_mode_0_micro(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x1234_5678);
    let mut a = rng.f();
    let b = rng.f();
    let c = rng.f();
    let d = rng.f();
    let s = M31(rng.m31());
    mark(0);
    mark(1);
    mark(10);
    for _ in 0..128 {
        a = core::hint::black_box(a).mul(core::hint::black_box(b));
    }
    core::hint::black_box(a);
    mark(11);
    mark(12);
    for _ in 0..128 {
        a = core::hint::black_box(a).square();
    }
    core::hint::black_box(a);
    mark(13);
    mark(14);
    for _ in 0..128 {
        a = core::hint::black_box(a).add(core::hint::black_box(b));
    }
    core::hint::black_box(a);
    mark(15);
    mark(16);
    for _ in 0..128 {
        a = core::hint::black_box(a).mul_m31(core::hint::black_box(s));
    }
    core::hint::black_box(a);
    mark(17);
    mark(18);
    for _ in 0..128 {
        a = pack4_f(&[
            core::hint::black_box(a),
            core::hint::black_box(b),
            core::hint::black_box(c),
            core::hint::black_box(d),
        ]);
    }
    core::hint::black_box(a);
    mark(19);
    let mut ddot = DenseDotF::new();
    mark(20);
    for _ in 0..128 {
        ddot.push(core::hint::black_box(a), core::hint::black_box(b));
    }
    core::hint::black_box(ddot.finish());
    mark(21);
    let mut sdot = ScalarDotF::new();
    mark(22);
    for _ in 0..128 {
        sdot.push(core::hint::black_box(a), core::hint::black_box(s));
    }
    core::hint::black_box(sdot.finish());
    mark(23);
    let mut ea = rng.e();
    let eb = rng.e();
    mark(24);
    for _ in 0..128 {
        ea = core::hint::black_box(ea).mul(core::hint::black_box(eb));
    }
    core::hint::black_box(ea);
    mark(25);
    mark(26);
    for _ in 0..128 {
        ea = core::hint::black_box(ea).square();
    }
    core::hint::black_box(ea);
    mark(27);
}

#[inline(never)]
fn run_mode_1a_quintic_terminal(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5155_494e);
    let (public, transition) = make_public_boxed(&mut rng);
    let alpha: [F; 10] = core::array::from_fn(|_| rng.f());
    let openings = fill_op16_f(&mut rng);
    let helpers = [rng.f(), rng.f()];
    let lambdas = [rng.f(), rng.f()];
    let chis = [rng.f(), rng.f()];
    let theta = rng.f();
    let other = rng.f();
    let z_eq: [F; 10] = core::array::from_fn(|_| rng.f());
    let mu = rng.f();
    let eta = rng.f();
    let mask = rng.f();

    mark(0);
    mark(1);

    mark(100);
    let selectors = qt::bench_selectors(core::hint::black_box(&alpha));
    core::hint::black_box(&selectors);
    mark(101);

    mark(102);
    let poseidon = qt::bench_poseidon16(core::hint::black_box(&openings[0]), core::hint::black_box(&selectors));
    core::hint::black_box(&poseidon);
    mark(103);

    mark(104);
    let semantic = qt::bench_payment(
        core::hint::black_box(&public),
        core::hint::black_box(&transition[0]),
        core::hint::black_box(&openings[0]),
        core::hint::black_box(&selectors),
    );
    core::hint::black_box(&semantic);
    mark(105);

    mark(106);
    let (copy_two, active) = qt::bench_copy_two(
        core::hint::black_box(&openings[0].z),
        core::hint::black_box(helpers),
        core::hint::black_box(&selectors),
        core::hint::black_box(lambdas),
        core::hint::black_box(chis),
        core::hint::black_box(1),
    );
    core::hint::black_box((copy_two, active));
    mark(107);

    mark(108);
    let (copy_one, active1) = qt::bench_copy_one(
        core::hint::black_box(&openings[0].z),
        core::hint::black_box(helpers[0]),
        core::hint::black_box(&selectors),
        core::hint::black_box(lambdas[0]),
        core::hint::black_box(chis[0]),
        core::hint::black_box(1),
    );
    core::hint::black_box((copy_one, active1));
    mark(109);

    mark(110);
    let comb_two = qt::bench_combine_two(
        core::hint::black_box(&poseidon),
        core::hint::black_box(&semantic),
        core::hint::black_box(copy_two[0]),
        core::hint::black_box(copy_two[1]),
        core::hint::black_box(theta),
        core::hint::black_box(other),
    );
    core::hint::black_box(comb_two);
    mark(111);

    mark(112);
    let comb_one = qt::bench_combine_one(
        core::hint::black_box(&poseidon),
        core::hint::black_box(&semantic),
        core::hint::black_box(copy_one),
        core::hint::black_box(theta),
    );
    core::hint::black_box(comb_one);
    mark(113);

    mark(120);
    let fin = qw::terminal_finish_f(
        core::hint::black_box(&z_eq),
        core::hint::black_box(&alpha),
        core::hint::black_box(comb_one),
        core::hint::black_box(mu),
        core::hint::black_box(eta),
        core::hint::black_box(active1),
        core::hint::black_box(helpers[0]),
        core::hint::black_box(mask),
    );
    core::hint::black_box(fin);
    mark(121);
}

#[inline(never)]
fn run_mode_1b_quintic_weights_horner(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x5748_4f52);
    let alpha: [F; 10] = core::array::from_fn(|_| rng.f());
    let fold = [rng.f(), rng.f()];
    let kappa = rng.f();
    let r: [F; 6] = core::array::from_fn(|_| rng.f());
    let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
        let x = r[2 * d];
        let y = r[2 * d + 1];
        let xy = x.mul(y);
        [F::ONE.sub(x).sub(y).add(xy), x.sub(xy), y.sub(xy), xy]
    });
    let mut eq_v = alloc::vec![F::ZERO; 64];
    for j in 0..64 {
        eq_v[j] = digits[0][j & 3].mul(digits[1][(j >> 2) & 3]).mul(digits[2][j >> 4]);
    }
    let eq: &[F; 64] = eq_v.as_slice().try_into().unwrap();
    let z2 = [
        qw::QuinticCirclePoint { x: rng.f(), y: rng.f() },
        qw::QuinticCirclePoint { x: rng.f(), y: rng.f() },
    ];
    let z3 = [
        z2[0],
        z2[1],
        qw::QuinticCirclePoint { x: rng.f(), y: rng.f() },
    ];
    let init_running = rng.f();
    let round_buf = build_rounds_f(&mut rng, &alpha, init_running);

    mark(0);
    mark(1);

    mark(114);
    let pw2 = qw::PointWeightsF::<2>::new(core::hint::black_box(alpha), core::hint::black_box(&z2));
    let w2 = pw2.at_table(
        core::hint::black_box(fold),
        core::hint::black_box(kappa),
        core::hint::black_box(r),
        core::hint::black_box(eq),
        core::hint::black_box(&digits),
    );
    core::hint::black_box(w2);
    mark(115);

    mark(116);
    let pw3 = qw::PointWeightsF::<3>::new(core::hint::black_box(alpha), core::hint::black_box(&z3));
    let w3 = pw3.at_table(
        core::hint::black_box(fold),
        core::hint::black_box(kappa),
        core::hint::black_box(r),
        core::hint::black_box(eq),
        core::hint::black_box(&digits),
    );
    core::hint::black_box(w3);
    mark(117);

    let mut running = core::hint::black_box(init_running);
    mark(118);
    for rd in 0..10 {
        let slice = &round_buf[rd * 560..(rd + 1) * 560];
        running = qw::wide_round_f(
            core::hint::black_box(slice),
            running,
            core::hint::black_box(alpha[rd]),
        )
        .unwrap();
    }
    core::hint::black_box(running);
    mark(119);
}

#[inline(never)]
fn run_mode_2_poseidon_f(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x504f_5332);
    let op16_fa = fill_op16_f(&mut rng);
    let op16_fb = fill_op16_f(&mut rng);
    let sel16_f = qp::StateOnlyPoseidonSelectors {
        block: rng.f(),
        local: core::array::from_fn(|_| rng.f()),
    };
    let op24_f = fill_op24_f(&mut rng);
    let mut sel24_v = alloc::vec![qp::Poseidon24SelectorsF { block: rng.f(), local: [F::ZERO; 32] }];
    for i in 0..32 {
        sel24_v[0].local[i] = rng.f();
    }

    mark(0);
    mark(1);

    mark(200);
    let r = qp::evaluate_state_only_poseidon_oracle_projected(
        core::hint::black_box(&op16_fa[0]),
        core::hint::black_box(&sel16_f),
    );
    core::hint::black_box(r);
    mark(201);

    mark(202);
    let r = qp::evaluate_poseidon24_f(
        core::hint::black_box(&op24_f[0]),
        core::hint::black_box(&sel24_v[0]),
    );
    core::hint::black_box(r);
    mark(203);

    mark(204);
    let r = qp::evaluate_poseidon2x16_shared_f(
        core::hint::black_box(&op16_fa[0]),
        core::hint::black_box(&op16_fb[0]),
        core::hint::black_box(&sel16_f),
    );
    core::hint::black_box(r);
    mark(205);

    mark(206);
    let ra = qp::evaluate_state_only_poseidon_oracle_projected(
        core::hint::black_box(&op16_fa[0]),
        core::hint::black_box(&sel16_f),
    );
    let rb = qp::evaluate_state_only_poseidon_oracle_projected(
        core::hint::black_box(&op16_fb[0]),
        core::hint::black_box(&sel16_f),
    );
    core::hint::black_box((ra, rb));
    mark(207);
}

#[inline(never)]
fn run_mode_3_poseidon_e(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x4550_4f53);
    let op16_ea = fill_op16_e(&mut rng);
    let op16_eb = fill_op16_e(&mut rng);
    let mut sel16_v = alloc::vec![ep::StateOnlyPoseidonSelectors { block: rng.e(), local: [E::ZERO; 16] }];
    for i in 0..16 {
        sel16_v[0].local[i] = rng.e();
    }
    let op24_e = fill_op24_e(&mut rng);
    let mut sel24_v = alloc::vec![qp::Poseidon24SelectorsE { block: rng.e(), local: [E::ZERO; 32] }];
    for i in 0..32 {
        sel24_v[0].local[i] = rng.e();
    }

    mark(0);
    mark(1);

    mark(208);
    let r = ep::evaluate_state_only_poseidon_oracle_projected(
        core::hint::black_box(&op16_ea[0]),
        core::hint::black_box(&sel16_v[0]),
    );
    core::hint::black_box(r);
    mark(209);

    mark(210);
    let r = qp::evaluate_poseidon24_e(
        core::hint::black_box(&op24_e[0]),
        core::hint::black_box(&sel24_v[0]),
    );
    core::hint::black_box(r);
    mark(211);

    mark(212);
    let r = qp::evaluate_poseidon2x16_shared_e(
        core::hint::black_box(&op16_ea[0]),
        core::hint::black_box(&op16_eb[0]),
        core::hint::black_box(&sel16_v[0]),
    );
    core::hint::black_box(r);
    mark(213);

    mark(214);
    let ra = ep::evaluate_state_only_poseidon_oracle_projected(
        core::hint::black_box(&op16_ea[0]),
        core::hint::black_box(&sel16_v[0]),
    );
    let rb = ep::evaluate_state_only_poseidon_oracle_projected(
        core::hint::black_box(&op16_eb[0]),
        core::hint::black_box(&sel16_v[0]),
    );
    core::hint::black_box((ra, rb));
    mark(215);
}

#[inline(never)]
fn run_mode_4_e_controls(seed: u64) {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x4543_5452);
    let (public, transition) = make_public_boxed(&mut rng);
    let alpha: [E; 10] = core::array::from_fn(|_| rng.e_five());
    let openings = fill_op16_e(&mut rng);
    let helpers = [rng.e(), rng.e()];
    let lambdas = [rng.k_in_e(), rng.k_in_e()];
    let chis = [rng.k_in_e(), rng.k_in_e()];
    let theta = rng.k_in_e();
    let other = rng.k_in_e();

    mark(0);
    mark(1);

    mark(300);
    let selectors = et::bench_e_selectors(core::hint::black_box(&alpha));
    core::hint::black_box(&selectors);
    mark(301);

    mark(302);
    let poseidon = et::bench_e_poseidon16(core::hint::black_box(&openings[0]), core::hint::black_box(&selectors));
    core::hint::black_box(&poseidon);
    mark(303);

    mark(304);
    let semantic = et::bench_e_payment(
        core::hint::black_box(&public),
        core::hint::black_box(&transition[0]),
        core::hint::black_box(&openings[0]),
        core::hint::black_box(&selectors),
    );
    core::hint::black_box(&semantic);
    mark(305);

    mark(306);
    let (copy_two, active) = et::bench_e_copy_two(
        core::hint::black_box(&openings[0].z),
        core::hint::black_box(helpers),
        core::hint::black_box(&selectors),
        core::hint::black_box(lambdas),
        core::hint::black_box(chis),
        core::hint::black_box(1),
    );
    core::hint::black_box((copy_two, active));
    mark(307);

    mark(308);
    let comb = et::bench_e_combine_two(
        core::hint::black_box(&poseidon),
        core::hint::black_box(&semantic),
        core::hint::black_box(copy_two[0]),
        core::hint::black_box(copy_two[1]),
        core::hint::black_box(theta),
        core::hint::black_box(other),
    );
    core::hint::black_box(comb);
    mark(309);
}

pub fn entry(_: &Pubkey, _: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let mode = data.first().copied().unwrap_or(0);
    let seed = data.get(1).copied().unwrap_or(17) as u64;
    match mode {
        0 => run_mode_0_micro(seed),
        1 => run_mode_1a_quintic_terminal(seed),
        2 => run_mode_1b_quintic_weights_horner(seed),
        3 => run_mode_2_poseidon_f(seed),
        4 => run_mode_3_poseidon_e(seed),
        5 => run_mode_4_e_controls(seed),
        _ => {}
    }
    Ok(())
}
'''

RUNNER_RS = r'''use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_message::{Message, VersionedMessage};
use solana_transaction::versioned::VersionedTransaction;

fn main() {
    let args: Vec<_> = std::env::args().collect();
    let id = Address::new_from_array([79; 32]);
    let payer = Address::new_from_array([80; 32]);
    let mut svm = LiteSVM::new().with_sigverify(false).with_blockhash_check(false);
    let mut budget = solana_compute_budget::compute_budget::ComputeBudget::new_with_defaults(false);
    budget.compute_unit_limit = 4_000_000;
    svm = svm.with_compute_budget(budget);
    svm.add_program(id, &std::fs::read(&args[1]).unwrap()).unwrap();
    svm.airdrop(&payer, 1_000_000_000).unwrap();
    for mode in 0u8..=5u8 {
        for seed in [17u8, 23, 31] {
            let ix = Instruction {
                program_id: id,
                accounts: vec![],
                data: vec![mode, seed],
            };
            let msg = VersionedMessage::Legacy(Message::new(&[ix], Some(&payer)));
            let tx = VersionedTransaction {
                signatures: vec![Default::default()],
                message: msg,
            };
            let result = svm.send_transaction(tx);
            let meta = match result {
                Ok(m) => m,
                Err(e) => panic!("mode={mode} seed={seed} failed: {e:?}"),
            };
            println!("MODE {mode} SEED {seed} CU {}", meta.compute_units_consumed);
            for log in meta.logs {
                println!("{log}");
            }
        }
    }
}
'''

DIFF_EXAMPLE_RS = r'''//! Native differential checks for quintic F kernels, pack_base4, DenseDot/ScalarDot,
//! Poseidon2 width-16 and width-24 Plonky3 KATs, and projected-oracle equivalence.
use aspis_core::field::{CM31, M31, QM31 as K, WideExact as E, P};
use aspis_statement::pool_v1::{
    point_poseidon as ep,
    quint_field::{
        qm31_pack_base4, DenseDot, Quintic as F, ScalarDot, P_U32, P_U64,
    },
    quint_poseidon as qp,
};

fn generic_mul_f(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    let f: [i128; 6] = [-6, -1, 0, 0, 0, 1];
    let mut c = [0i128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += a[i] as i128 * b[j] as i128;
        }
    }
    for k in (5..9).rev() {
        let t = c[k];
        for j in 0..5 {
            c[k - 5 + j] -= t * f[j];
        }
    }
    core::array::from_fn(|i| c[i].rem_euclid(P as i128) as u32)
}

fn generic_add_f(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ((a[i] as u64 + b[i] as u64) % P_U64) as u32)
}

fn generic_sub_f(a: [u32; 5], b: [u32; 5]) -> [u32; 5] {
    core::array::from_fn(|i| ((a[i] as u64 + P_U64 - b[i] as u64) % P_U64) as u32)
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn limb(&mut self, case: usize) -> u32 {
        match case {
            0 => 0,
            1 => P_U32 - 1,
            2 => 1,
            _ => (self.next() % P_U64) as u32,
        }
    }
    fn f(&mut self, case: usize) -> F {
        F(core::array::from_fn(|_| self.limb(case)))
    }
}

fn main() {
    assert!(!cfg!(debug_assertions), "must run in release mode");
    let mut rng = Rng(0x2026_1213_5155_494e);

    // 1. Field arithmetic: mul, square, add, sub, neg, mul_m31, mul_add, pow5, pack_base4
    for case in 0..10_000 {
        let a = rng.f(case);
        let b = rng.f(case);
        let c = rng.f(case);
        let d = rng.f(case);
        let s = M31(rng.limb(case));
        assert_eq!(a.mul(b).0, generic_mul_f(a.0, b.0), "mul case {case}");
        assert_eq!(a.square().0, generic_mul_f(a.0, a.0), "square case {case}");
        assert_eq!(a.add(b).0, generic_add_f(a.0, b.0), "add case {case}");
        assert_eq!(a.sub(b).0, generic_sub_f(a.0, b.0), "sub case {case}");
        assert_eq!(a.neg().0, generic_sub_f([0; 5], a.0), "neg case {case}");
        assert_eq!(a.mul_m31(s).0, generic_mul_f(a.0, [s.0, 0, 0, 0, 0]), "mul_m31 case {case}");
        assert_eq!(
            a.mul_add(b, c).0,
            generic_add_f(generic_mul_f(a.0, b.0), c.0),
            "mul_add case {case}"
        );
        let p5 = a.mul(a).mul(a).mul(a).mul(a);
        assert_eq!(a.pow5(), p5, "pow5 case {case}");

        // pack_base4 == a + X*b + X^2*c + X^3*d
        let x1 = F::X;
        let x2 = x1.mul(x1);
        let x3 = x2.mul(x1);
        let want_pack = a.add(b.mul(x1)).add(c.mul(x2)).add(d.mul(x3));
        assert_eq!(qm31_pack_base4(&[a, b, c, d]), want_pack, "pack_base4 case {case}");
    }
    println!("quintic arithmetic + square + mul_add + pack_base4: 10000 cases passed");

    // 2. DenseDot & ScalarDot (including 4096-term maximal-limb boundary)
    for len in [1usize, 2, 3, 4, 5, 7, 11, 16, 64, 4096] {
        let mut ddot = DenseDot::new();
        let mut sdot = ScalarDot::new();
        let mut want_d = F::ZERO;
        let mut want_s = F::ZERO;
        for j in 0..len {
            let x = if len == 4096 { F([P_U32 - 1; 5]) } else { rng.f(j + 10) };
            let y = if len == 4096 { F([P_U32 - 1; 5]) } else { rng.f(j + 20) };
            let w = if len == 4096 { M31(P_U32 - 1) } else { M31(rng.limb(j + 30)) };
            ddot.push(x, y);
            want_d = want_d.add(x.mul(y));
            sdot.push(x, w);
            want_s = want_s.add(x.mul_m31(w));
        }
        assert_eq!(ddot.finish(), want_d, "DenseDot len {len}");
        assert_eq!(sdot.finish(), want_s, "ScalarDot len {len}");
    }
    println!("DenseDot & ScalarDot (up to 4096 maximal-limb terms): passed");

    // 3. external_linear_packed_f vs pack_base4(external_linear_lazy_f) for W=16 and W=24
    for case in 0..1000 {
        let s16: [F; 16] = core::array::from_fn(|_| rng.f(case));
        let mut full16 = s16;
        qp::external_linear_lazy_f(&mut full16);
        let packed16 = qp::external_linear_packed_f::<16, 4>(s16);
        for g in 0..4 {
            assert_eq!(packed16[g], qm31_pack_base4(&full16[4 * g..4 * g + 4]));
        }
        let s24: [F; 24] = core::array::from_fn(|_| rng.f(case));
        let mut full24 = s24;
        qp::external_linear_lazy_f(&mut full24);
        let packed24 = qp::external_linear_packed_f::<24, 6>(s24);
        for g in 0..6 {
            assert_eq!(packed24[g], qm31_pack_base4(&full24[4 * g..4 * g + 4]));
        }
    }
    println!("external_linear_packed_f (width 16 and 24): 1000 cases passed");

    // 4. Official Plonky3 0.6.1 Poseidon2 KATs for width 16 and width 24 lifted to F!
    {
        let st = qp::permute16_kat_f();
        let kat16: [u32; 16] = [
            0x0b2c803a, 0x5b1ee4d1, 0x49c6b1e3, 0x2cdc280c, 0x310a60c8, 0x530a729e, 0x4e61bcb4,
            0x2e84d3c3, 0x58709c08, 0x7e82ac42, 0x2162bcef, 0x6d153ab6, 0x742cf0e3, 0x2f21632d,
            0x61adce1e, 0x1973d6f1,
        ];
        for l in 0..16 {
            assert_eq!(st[l], F::from_m31(M31(kat16[l])), "KAT16 lane {l}");
        }
    }
    {
        let mut st: [F; 24] = core::array::from_fn(|i| F::from_m31(M31(i as u32)));
        qp::external_linear_lazy_f(&mut st);
        for r in 0..4 {
            for l in 0..24 { st[l] = st[l].add_m31(qp::EXTERNAL_INITIAL_24[r][l]).pow5(); }
            qp::external_linear_lazy_f(&mut st);
        }
        for r in 0..22 {
            st[0] = st[0].add_m31(qp::INTERNAL_24[r]).pow5();
            qp::internal_linear_lazy_f(&mut st, &qp::INTERNAL_SHIFTS_24);
        }
        for r in 0..4 {
            for l in 0..24 { st[l] = st[l].add_m31(qp::EXTERNAL_FINAL_24[r][l]).pow5(); }
            qp::external_linear_lazy_f(&mut st);
        }
        let kat24: [u32; 24] = [
            0x2040f051, 0x7261dbfa, 0x4fbd519e, 0x2320ecaf, 0x039ef27c, 0x48d60ad5, 0x73ca17ff,
            0x6023111a, 0x6c5e31e7, 0x373cd90d, 0x75a3ae11, 0x00ecc878, 0x33a7c097, 0x244c2171,
            0x7552a38e, 0x58d20817, 0x00feecb7, 0x47c43c88, 0x30d3001c, 0x24d09ba6, 0x71f241d9,
            0x1c72ab2e, 0x4749f79d, 0x61ff7579,
        ];
        for l in 0..24 {
            assert_eq!(st[l], F::from_m31(M31(kat24[l])), "KAT24 lane {l}");
        }
    }
    println!("Plonky3 0.6.1 Poseidon2 width-16 and width-24 KATs in F: passed");

    // 5. Verify shared 2x16 equals 2 independent width-16 calls in both F and E!
    {
        let opa_f = qp::StateOnlyPoseidonOpenings {
            z: core::array::from_fn(|_| rng.f(5)),
            succ_z: core::array::from_fn(|_| rng.f(5)),
            xor12_z: core::array::from_fn(|_| rng.f(5)),
        };
        let opb_f = qp::StateOnlyPoseidonOpenings {
            z: core::array::from_fn(|_| rng.f(5)),
            succ_z: core::array::from_fn(|_| rng.f(5)),
            xor12_z: core::array::from_fn(|_| rng.f(5)),
        };
        let sel_f = qp::StateOnlyPoseidonSelectors {
            block: rng.f(5),
            local: core::array::from_fn(|_| rng.f(5)),
        };
        let sh = qp::evaluate_poseidon2x16_shared_f(&opa_f, &opb_f, &sel_f);
        let ra = qp::evaluate_state_only_poseidon_oracle_projected(&opa_f, &sel_f);
        let rb = qp::evaluate_state_only_poseidon_oracle_projected(&opb_f, &sel_f);
        assert_eq!(&sh[0..4], &ra[..]);
        assert_eq!(&sh[4..8], &rb[..]);

        let mut e_val = || E::from_limbs(core::array::from_fn(|_| rng.limb(5))).unwrap();
        let opa_e = ep::StateOnlyPoseidonOpenings {
            z: core::array::from_fn(|_| e_val()),
            succ_z: core::array::from_fn(|_| e_val()),
            xor12_z: core::array::from_fn(|_| e_val()),
        };
        let opb_e = ep::StateOnlyPoseidonOpenings {
            z: core::array::from_fn(|_| e_val()),
            succ_z: core::array::from_fn(|_| e_val()),
            xor12_z: core::array::from_fn(|_| e_val()),
        };
        let sel_e = ep::StateOnlyPoseidonSelectors {
            block: e_val(),
            local: core::array::from_fn(|_| e_val()),
        };
        let sh_e = qp::evaluate_poseidon2x16_shared_e(&opa_e, &opb_e, &sel_e);
        let ra_e = ep::evaluate_state_only_poseidon_oracle_projected(&opa_e, &sel_e);
        let rb_e = ep::evaluate_state_only_poseidon_oracle_projected(&opb_e, &sel_e);
        assert_eq!(&sh_e[0..4], &ra_e[..]);
        assert_eq!(&sh_e[4..8], &rb_e[..]);
    }
    println!("2x width-16 shared vs independent oracle equivalence in F and E: passed");

    // 6. Verify width-24 projected oracle vanishes on a real Plonky3 width-24 trace at every active row 0..=14
    {
        let mut trace = [[F::ZERO; 24]; 16];
        let mut st: [F; 24] = core::array::from_fn(|i| F::from_m31(M31(i as u32)));
        trace[0] = st;
        // Row 0: xor12 = 0, leading external + initial[0], initial[1]
        qp::external_linear_lazy_f(&mut st);
        for r in 0..2 {
            for l in 0..24 { st[l] = st[l].add_m31(qp::EXTERNAL_INITIAL_24[r][l]).pow5(); }
            qp::external_linear_lazy_f(&mut st);
        }
        trace[1] = st;
        for r in 2..4 {
            for l in 0..24 { st[l] = st[l].add_m31(qp::EXTERNAL_INITIAL_24[r][l]).pow5(); }
            qp::external_linear_lazy_f(&mut st);
        }
        trace[2] = st;
        for p in 0..11 {
            for sub in 0..2 {
                st[0] = st[0].add_m31(qp::INTERNAL_24[2 * p + sub]).pow5();
                qp::internal_linear_lazy_f(&mut st, &qp::INTERNAL_SHIFTS_24);
            }
            trace[3 + p] = st;
        }
        for p in 0..2 {
            for sub in 0..2 {
                for l in 0..24 { st[l] = st[l].add_m31(qp::EXTERNAL_FINAL_24[2 * p + sub][l]).pow5(); }
                qp::external_linear_lazy_f(&mut st);
            }
            trace[14 + p] = st;
        }
        for row in 0..15 {
            let mut local = [F::ZERO; 32];
            local[row] = F::ONE;
            let op = qp::Poseidon24OpeningsF {
                z: trace[row],
                succ_z: trace[row + 1],
                xor12_z: [F::ZERO; 24],
            };
            let sel = qp::Poseidon24SelectorsF { block: F::ONE, local };
            assert_eq!(qp::evaluate_poseidon24_f(&op, &sel), [F::ZERO; 6], "F width-24 row {row}");

            // Same check in E!
            let mut local_e = [E::ZERO; 32];
            local_e[row] = E::ONE;
            let lift_e = |x: F| E::from_qm31(K::from_cm31(CM31::from_m31(M31(x.0[0]))));
            let op_e = qp::Poseidon24OpeningsE {
                z: trace[row].map(lift_e),
                succ_z: trace[row + 1].map(lift_e),
                xor12_z: [E::ZERO; 24],
            };
            let sel_e = qp::Poseidon24SelectorsE { block: E::ONE, local: local_e };
            assert_eq!(qp::evaluate_poseidon24_e(&op_e, &sel_e), [E::ZERO; 6], "E width-24 row {row}");
        }
    }
    println!("width-24 projected oracle vanishes on all 15 two-round transitions in F and E: passed");

    // 7. Differential test of wide_round_f against direct Horner evaluation on 1000 rounds
    {
        use aspis_statement::pool_v1::quint_weights::wide_round_f;
        let inv2 = M31(1_073_741_824);
        for case in 0..1000 {
            let alpha = rng.f(case);
            let running = rng.f(case + 1);
            let mut coeffs = [F::ZERO; 28];
            let mut sum_hi = F::ZERO;
            for i in 1..28 {
                coeffs[i] = rng.f(case + i + 2);
                sum_hi = sum_hi.add(coeffs[i]);
            }
            coeffs[0] = running.sub(sum_hi).mul_m31(inv2);
            let mut bytes = [0u8; 560];
            for i in 0..28 {
                for l in 0..5 {
                    bytes[20 * i + 4 * l..20 * i + 4 * l + 4].copy_from_slice(&coeffs[i].0[l].to_le_bytes());
                }
            }
            let got = wide_round_f(&bytes, running, alpha).unwrap();
            let mut want = coeffs[27];
            for j in (0..27).rev() {
                want = want.mul(alpha).add(coeffs[j]);
            }
            assert_eq!(got, want, "wide_round_f case {case}");
        }
    }
    println!("wide_round_f (decode + boundary + 27-step Horner): 1000 rounds passed");
}
'''


def main() -> None:
    root = Path(sys.argv[1])
    pool_v1 = root / "crates/aspis-statement/src/pool_v1"
    (pool_v1 / "quint_field.rs").write_text(QUINT_FIELD_RS)
    (pool_v1 / "quint_poseidon.rs").write_text(QUINT_POSEIDON_RS)
    (pool_v1 / "quint_weights.rs").write_text(QUINT_WEIGHTS_HORNER_RS)
    port_copy_and_terminal(pool_v1)

    mod_rs = pool_v1 / "mod.rs"
    mod_txt = mod_rs.read_text()
    if "pub mod quint_field;" not in mod_txt:
        mod_txt += "\npub mod quint_field;\npub mod quint_poseidon;\npub mod quint_copy;\npub mod quint_terminal;\npub mod quint_weights;\n"
        mod_rs.write_text(mod_txt)

    # Ensure `point_poseidon` and `point_terminal` are public in mod.rs for Mode 2/3 E controls.
    mod_txt = mod_rs.read_text()
    for m in ["point_field", "point_poseidon", "point_copy", "point_terminal"]:
        mod_txt = mod_txt.replace(f"\nmod {m};", f"\npub mod {m};")
        mod_txt = mod_txt.replace(f"\npub(crate) mod {m};", f"\npub mod {m};")
    mod_rs.write_text(mod_txt)

    # Write SBF diagnostic program, native differential test example, and LiteSVM runner.
    (root / "programs/r1-cost-probe/src/lib.rs").write_text(DIAG_LIB_RS)
    (root / "crates/aspis-statement/examples/quint_diff.rs").write_text(DIFF_EXAMPLE_RS)
    (root / "stage/proofs/emission/r1-cost-probe/src/bin/quint_runner.rs").write_text(RUNNER_RS)
    print(f"Wrote quintic diagnostic sources into {root}")


if __name__ == "__main__":
    main()
