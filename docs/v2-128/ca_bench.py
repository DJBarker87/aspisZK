#!/usr/bin/env python3
"""Reproducible SBF v3 verifier & native single-threaded prover benchmark overlay
for the Aspis V2 hybrid challenge field G = F[Y]/(Y^2 + 1) (|G| = p^10 ~ 2^310)
and simultaneous 3-point OOD reordering.

Applies to a disposable sibling copy of the F5H-A4T workspace (`ca-20261214`).
Installs:
  1. `crates/aspis-core/src/field/decic.rs`: G = F[Y]/(Y^2 + 1) arithmetic
     (delayed-reduction Karatsuba G::mul, 2-mul G::square, mixed G*F and G*M31,
     DenseDotGF, and two-block SHA-256 samplers ordinary_sample_g / gamma_sample_g).
  2. `crates/aspis-r1-cost-probe/src/ca_proto.rs`: side-by-side F baseline (calling
     verbatim F5H-A4T functions) vs Hybrid G sections (powers-of-gamma and
     independent affine per-column coefficients, commuted claim batching,
     joint_base_g, line_sums_and_cubic_g, finish_relation_round_g, final_rounds_g,
     final_message_at_g, factored PointWeights::at_table_g, simultaneous OOD,
     folded leaf SHA-256, canonical scan, and 4-ary/binary Merkle controls).
  3. `crates/aspis-r1-cost-probe/examples/ca_diff.rs`: 10,000-case differential test
     of every G primitive and every modified verifier section.
  4. `crates/aspis-r1-cost-probe/examples/ca_prover_bench.rs`: single-threaded native
     benchmark of whole-domain (2^24 fibres) opening folding and commitment in F vs G.
  5. Diagnostic SBF v3 entrypoint in `programs/r1-cost-probe/src/lib.rs` matching
     `quint_runner` (modes 0..=5 x seeds 17, 23, 31).

Usage: python3 ca_bench.py <workspace_root>
"""
from pathlib import Path
import sys


DECIC_RS = r'''//! Quadratic extension G = F[Y] / (Y^2 + 1) over F = M31[X] / (X^5 - X - 6).
//!
//! Because p = 2^31 - 1 == 3 (mod 4) and [F : M31] = 5 is odd, (p^5 - 1)/2 is odd,
//! so (-1)^((p^5 - 1)/2) = -1 in F and Y^2 + 1 is irreducible over F.
//! Thus |G| = p^10 ~ 2^310.000000 and Karatsuba multiplication uses 3 F::mul with
//! zero constant multiplications for Y^2 = -1.
#![allow(clippy::should_implement_trait)]

use super::quintic::{gamma_sample_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64};
use super::M31;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Decic {
    pub lo: F,
    pub hi: F,
}

impl Decic {
    pub const ZERO: Self = Self { lo: F::ZERO, hi: F::ZERO };
    pub const ONE: Self = Self { lo: F::ONE, hi: F::ZERO };
    pub const Y: Self = Self { lo: F::ZERO, hi: F::ONE };

    #[inline(always)]
    pub const fn new(lo: F, hi: F) -> Self {
        Self { lo, hi }
    }

    #[inline(always)]
    pub const fn from_f(lo: F) -> Self {
        Self { lo, hi: F::ZERO }
    }

    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self { lo: F::from_m31(v), hi: F::ZERO }
    }

    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != 40 {
            return None;
        }
        let lo = F::from_le_bytes(&b[..20])?;
        let hi = F::from_le_bytes(&b[20..40])?;
        Some(Self { lo, hi })
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 40] {
        let mut out = [0u8; 40];
        out[..20].copy_from_slice(&self.lo.to_le_bytes());
        out[20..40].copy_from_slice(&self.hi.to_le_bytes());
        out
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { lo: self.lo.add(rhs.lo), hi: self.hi.add(rhs.hi) }
    }

    #[inline(always)]
    pub fn add_f(self, rhs: F) -> Self {
        Self { lo: self.lo.add(rhs), hi: self.hi }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { lo: self.lo.sub(rhs.lo), hi: self.hi.sub(rhs.hi) }
    }

    #[inline(always)]
    pub fn sub_f(self, rhs: F) -> Self {
        Self { lo: self.lo.sub(rhs), hi: self.hi }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        Self { lo: self.lo.neg(), hi: self.hi.neg() }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        Self { lo: self.lo.double(), hi: self.hi.double() }
    }

    #[inline(always)]
    pub fn mul_m31(self, rhs: M31) -> Self {
        Self { lo: self.lo.mul_m31(rhs), hi: self.hi.mul_m31(rhs) }
    }

    /// Mixed F x G multiplication: (lo + hi*Y) * f = (lo*f) + (hi*f)*Y (2 F::mul).
    #[inline(always)]
    pub fn mul_f(self, rhs: F) -> Self {
        Self { lo: self.lo.mul(rhs), hi: self.hi.mul(rhs) }
    }

    /// Mixed fused multiply-add: self * f + add (2 F::mul_add).
    #[inline(always)]
    pub fn mul_f_add(self, rhs: F, add: Self) -> Self {
        Self {
            lo: self.lo.mul_add(rhs, add.lo),
            hi: self.hi.mul_add(rhs, add.hi),
        }
    }

    /// Delayed-reduction Karatsuba multiplication in G = F[Y]/(Y^2 + 1) (3 F::mul_raw).
    /// Each raw limb of p0, p1, p2 is strictly below 50*P, so:
    ///   p0[k] + 64*P - p1[k]       in (14*P, 114*P) < P * 2^31
    ///   p2[k] + 128*P - p0[k] - p1[k] in (28*P, 178*P) < P * 2^31
    /// Both reduce canonically with a single `red1`.
    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let p0 = self.lo.mul_raw(rhs.lo);
        let p1 = self.hi.mul_raw(rhs.hi);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_raw(sb);
        const OFF64: u64 = 64 * P_U64;
        const OFF128: u64 = 128 * P_U64;
        Self {
            lo: F([
                red1(p0[0] + OFF64 - p1[0]),
                red1(p0[1] + OFF64 - p1[1]),
                red1(p0[2] + OFF64 - p1[2]),
                red1(p0[3] + OFF64 - p1[3]),
                red1(p0[4] + OFF64 - p1[4]),
            ]),
            hi: F([
                red1(p2[0] + OFF128 - p0[0] - p1[0]),
                red1(p2[1] + OFF128 - p0[1] - p1[1]),
                red1(p2[2] + OFF128 - p0[2] - p1[2]),
                red1(p2[3] + OFF128 - p0[3] - p1[3]),
                red1(p2[4] + OFF128 - p0[4] - p1[4]),
            ]),
        }
    }

    /// Fused delayed-reduction Karatsuba multiply-add: self * rhs + add.
    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let p0 = self.lo.mul_raw(rhs.lo);
        let p1 = self.hi.mul_raw(rhs.hi);
        let sa = self.lo.add(self.hi);
        let sb = rhs.lo.add(rhs.hi);
        let p2 = sa.mul_raw(sb);
        const OFF64: u64 = 64 * P_U64;
        const OFF128: u64 = 128 * P_U64;
        Self {
            lo: F([
                red1(p0[0] + OFF64 - p1[0] + add.lo.0[0] as u64),
                red1(p0[1] + OFF64 - p1[1] + add.lo.0[1] as u64),
                red1(p0[2] + OFF64 - p1[2] + add.lo.0[2] as u64),
                red1(p0[3] + OFF64 - p1[3] + add.lo.0[3] as u64),
                red1(p0[4] + OFF64 - p1[4] + add.lo.0[4] as u64),
            ]),
            hi: F([
                red1(p2[0] + OFF128 - p0[0] - p1[0] + add.hi.0[0] as u64),
                red1(p2[1] + OFF128 - p0[1] - p1[1] + add.hi.0[1] as u64),
                red1(p2[2] + OFF128 - p0[2] - p1[2] + add.hi.0[2] as u64),
                red1(p2[3] + OFF128 - p0[3] - p1[3] + add.hi.0[3] as u64),
                red1(p2[4] + OFF128 - p0[4] - p1[4] + add.hi.0[4] as u64),
            ]),
        }
    }

    /// 2-multiplication squaring: (a + b*Y)^2 = (a - b)(a + b) + 2*a*b*Y.
    #[inline(always)]
    pub fn square(self) -> Self {
        let lo = self.lo.sub(self.hi).mul(self.lo.add(self.hi));
        let r = self.lo.mul_raw(self.hi);
        let hi = F([
            red1(2 * r[0]),
            red1(2 * r[1]),
            red1(2 * r[2]),
            red1(2 * r[3]),
            red1(2 * r[4]),
        ]);
        Self { lo, hi }
    }
}

/// Delayed-reduction dot product of G elements with F scalars: sum_i g_i * f_i.
pub struct DenseDotGF {
    lo: DenseDot,
    hi: DenseDot,
}

impl DenseDotGF {
    #[inline(always)]
    pub fn new() -> Self {
        Self { lo: DenseDot::new(), hi: DenseDot::new() }
    }

    #[inline(always)]
    pub fn push(&mut self, g: Decic, f: F) {
        self.lo.push(g.lo, f);
        self.hi.push(g.hi, f);
    }

    #[inline(always)]
    pub fn finish(self) -> Decic {
        Decic { lo: self.lo.finish(), hi: self.hi.finish() }
    }
}

impl Default for DenseDotGF {
    fn default() -> Self {
        Self::new()
    }
}

/// Sample a uniform element of G from two domain-separated 256-bit SHA-256 blocks.
/// Exact maximum atom: a_5^2 = 2^-310.000000.
#[inline(always)]
pub fn ordinary_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: ordinary_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}

/// Sample a nonzero element of (F \ {0}) x F subset G \ {0} from two 256-bit blocks.
/// Zero abort probability; exact maximum atom: a_{5,nz} * a_5 = 2^-310.000000.
#[inline(always)]
pub fn gamma_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: gamma_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}
'''


CA_PROTO_RS = r'''//! Side-by-side F5H-A4T/A2T (F) vs Hybrid G = F[Y]/(Y^2 + 1) verifier sections
//! and simultaneous 3-point OOD reordering for SBF v3 measurement and native differential tests.
#![allow(dead_code, clippy::needless_range_loop)]

use alloc::vec::Vec;
use aspis_core::field::decic::{gamma_sample_g, ordinary_sample_g, Decic as G, DenseDotGF};
use aspis_core::field::quintic::{
    circle_point_from_param_f, fold_m31, ordinary_sample_f, red_u64, DenseDot, Quintic as F,
    QuinticCirclePoint, P_U64,
};
use aspis_core::field::M31;
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use crate::f5w24_format::{
    BASE_COLS, C1_LEAF_BYTES, C1_POINT_BYTES, C2_LEAF_BYTES, C2_POINT_BYTES, COLS, F_BYTES,
    FOLDED_LEAF_BYTES, OPENING_BYTES, QUERIES,
};
use crate::f5w24_one_tx::{joint_base_f5, line_sums_and_cubic_f5, QueryGeometryF5};
use crate::f5w24_verify::{sample_ood_f_triple, TranscriptF5, OOD_MAX_ATTEMPTS};
use crate::f5w24_weights::{
    field_f, kappa_sum_f, powers_f, PointWeightsF5W24, S2_INACTIVE_GROUPS,
};
use crate::transport::TAU;
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub const G_BYTES: usize = 40;
pub const FOLDED_LEAF_BYTES_G: usize = 4 * G_BYTES; // 160
pub const OPENING_BYTES_G: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES_G + 32; // 928

#[inline(always)]
pub fn field_g(bytes: &[u8], i: usize) -> G {
    let b = &bytes[40 * i..40 * i + 40];
    G {
        lo: field_f(&b[..20], 0),
        hi: field_f(&b[20..40], 0),
    }
}

#[inline(always)]
pub fn powers_g<const N: usize>(x: G) -> [G; N] {
    let mut out = [G::ZERO; N];
    let mut p = G::ONE;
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

#[inline(always)]
pub fn kappa_sum_gf(kappa: F, parts: &[G; 8]) -> G {
    let mut sum = parts[7];
    let mut kind = 7;
    while kind > 0 {
        kind -= 1;
        sum = sum.mul_f_add(kappa, parts[kind]);
    }
    sum
}

/// Simultaneous 3-point OOD sampler (OOD.md Section 7):
/// Absorbs r27 once, draws (z0, z1, z2) atomically from one state with domain-separated
/// tags [1, draw_idx, counter], checks pairwise distinctness, and advances once with
/// [2, c0, c1, c2]. Endpoints (endpoint0 || endpoint1 || y2 = 1,800 B) are absorbed
/// together at row 30.
#[inline(never)]
pub fn sample_ood_f_simul<H: Digest32>(
    state: [u8; 32],
    r27: &[u8],
    hash: H,
) -> Option<([QuinticCirclePoint; 3], [u8; 32])> {
    let absorbed = hash.digest(&[&state, &[0, 0xa0 + 27], r27]);
    let mut pts = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
    let mut counters = [0u8; 3];
    let mut draw = 0u8;
    while draw < 3 {
        let mut c = 0u8;
        let mut found = false;
        while c < OOD_MAX_ATTEMPTS {
            let block = hash.digest(&[&absorbed, &[1, draw, c]]);
            let t = ordinary_sample_f(&block);
            if let Some(pt) = circle_point_from_param_f(t) {
                pts[draw as usize] = pt;
                counters[draw as usize] = c;
                found = true;
                break;
            }
            c += 1;
        }
        if !found {
            return None;
        }
        draw += 1;
    }
    if pts[0] == pts[1] || pts[0] == pts[2] || pts[1] == pts[2] {
        return None;
    }
    let next = hash.digest(&[&absorbed, &[2, counters[0], counters[1], counters[2]]]);
    Some((pts, next))
}

/// Two-block transcript scalar in G.
#[inline(never)]
pub fn scalar_g<H: Digest32>(t: &mut TranscriptF5<H>, row: u8, payload: &[u8], nonzero: bool, hash: H) -> G {
    t.absorb(row, payload);
    let b0 = hash.digest(&[&t.state, &[1, 0]]);
    let b1 = hash.digest(&[&t.state, &[1, 1]]);
    t.state = hash.digest(&[&t.state, &[2]]);
    if nonzero {
        gamma_sample_g(&b0, &b1)
    } else {
        ordinary_sample_g(&b0, &b1)
    }
}

/// Independent affine column-batching coefficients g[0] = 1, g[1..30] = c_j in G
/// drawn from 58 domain-separated SHA-256 blocks off one absorbed state (zero G::mul).
#[inline(never)]
pub fn sample_affine_g<H: Digest32>(
    t: &mut TranscriptF5<H>,
    row: u8,
    payload: &[u8],
    hash: H,
) -> [G; COLS] {
    t.absorb(row, payload);
    let mut out = [G::ZERO; COLS];
    out[0] = G::ONE;
    let mut j = 1usize;
    while j < COLS {
        let idx = j as u8;
        let b0 = hash.digest(&[&t.state, &[1, idx, 0]]);
        let b1 = hash.digest(&[&t.state, &[1, idx, 1]]);
        out[j] = ordinary_sample_g(&b0, &b1);
        j += 1;
    }
    t.state = hash.digest(&[&t.state, &[2]]);
    out
}

/// Baseline F claim batching (verbatim f5w24_verify.rs:309-349).
#[inline(never)]
pub fn batch_parts_and_horner_f5_ref(
    g: &[F; COLS],
    values: &[F],
    endpoint0: &[F],
    endpoint1: &[F],
    y2_bytes: &[u8],
    inactive: F,
    kappa: F,
) -> F {
    let mut parts = [F::ZERO; 8];
    parts[0] = inactive;
    for row in 0..4 {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], values[COLS * row + j]);
        }
        parts[1 + row] = values[COLS * row].add(dot.finish());
    }
    {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], endpoint0[j]);
        }
        parts[5] = endpoint0[0].add(dot.finish());
    }
    {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], endpoint1[j]);
        }
        parts[6] = endpoint1[0].add(dot.finish());
    }
    {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], field_f(y2_bytes, j));
        }
        parts[7] = field_f(y2_bytes, 0).add(dot.finish());
    }
    kappa_sum_f(kappa, &parts)
}

/// Naive G claim batching (7 DenseDotGF + kappa_sum_gf: 420 F-muls).
#[inline(never)]
pub fn batch_parts_and_horner_g_naive(
    g: &[G; COLS],
    values: &[F],
    endpoint0: &[F],
    endpoint1: &[F],
    y2_bytes: &[u8],
    inactive: G,
    kappa: F,
) -> G {
    let mut parts = [G::ZERO; 8];
    parts[0] = inactive;
    for row in 0..4 {
        let mut dot = DenseDotGF::new();
        for j in 1..COLS {
            dot.push(g[j], values[COLS * row + j]);
        }
        parts[1 + row] = dot.finish().add_f(values[COLS * row]);
    }
    {
        let mut dot = DenseDotGF::new();
        for j in 1..COLS {
            dot.push(g[j], endpoint0[j]);
        }
        parts[5] = dot.finish().add_f(endpoint0[0]);
    }
    {
        let mut dot = DenseDotGF::new();
        for j in 1..COLS {
            dot.push(g[j], endpoint1[j]);
        }
        parts[6] = dot.finish().add_f(endpoint1[0]);
    }
    {
        let mut dot = DenseDotGF::new();
        for j in 1..COLS {
            dot.push(g[j], field_f(y2_bytes, j));
        }
        parts[7] = dot.finish().add_f(field_f(y2_bytes, 0));
    }
    kappa_sum_gf(kappa, &parts)
}

/// Commuted G claim batching: pull kappa (in F) inside g[j] (in G).
///   claim = inactive + kappa * (h_0 + sum_{j=1}^{29} g[j] * h_j),
/// where h_j = sum_{k=0}^6 kappa^k * V_{k+1, j} is computed purely in F (180 F::mul_add),
/// followed by two sequential 29-term F::DenseDot passes (lo then hi, 1 live DenseDot)
/// + 1 G*F mul-add = 240 F-muls with zero DenseDotGF register spills.
#[inline(never)]
pub fn batch_parts_and_horner_g_commuted(
    g: &[G; COLS],
    values: &[F],
    endpoint0: &[F],
    endpoint1: &[F],
    y2_bytes: &[u8],
    inactive: G,
    kappa: F,
) -> G {
    let mut h = [F::ZERO; COLS];
    let mut j = 0usize;
    while j < COLS {
        let mut v = field_f(y2_bytes, j);
        v = v.mul_add(kappa, endpoint1[j]);
        v = v.mul_add(kappa, endpoint0[j]);
        v = v.mul_add(kappa, values[3 * COLS + j]);
        v = v.mul_add(kappa, values[2 * COLS + j]);
        v = v.mul_add(kappa, values[COLS + j]);
        h[j] = v.mul_add(kappa, values[j]);
        j += 1;
    }
    let mut dot_lo = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_lo.push(g[j].lo, h[j]);
        j += 1;
    }
    let lo = dot_lo.finish().add(h[0]);
    let mut dot_hi = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_hi.push(g[j].hi, h[j]);
        j += 1;
    }
    let hi = dot_hi.finish();
    G::new(lo, hi).mul_f_add(kappa, inactive)
}

/// Helper: reduce the 29 non-zero columns of `acc` for one fibre slot `k` and contract
/// against `g[1..30]` with one live F::DenseDot at a time (lo pass then hi pass).
#[inline(never)]
fn joint_base_slot_g(acc: &[u64], g: &[G; COLS], k: usize) -> G {
    let a0 = 5 * k;
    let col0 = F([
        red_u64(acc[a0]),
        red_u64(acc[a0 + 1]),
        red_u64(acc[a0 + 2]),
        red_u64(acc[a0 + 3]),
        red_u64(acc[a0 + 4]),
    ]);
    let mut vals = [F::ZERO; COLS];
    let mut j = 1usize;
    while j < BASE_COLS {
        let a = 20 * j + 5 * k;
        vals[j] = F([
            red_u64(acc[a]),
            red_u64(acc[a + 1]),
            red_u64(acc[a + 2]),
            red_u64(acc[a + 3]),
            red_u64(acc[a + 4]),
        ]);
        j += 1;
    }
    for (col_idx, base_lane) in [(29usize, BASE_COLS), (27usize, BASE_COLS + 5), (28usize, BASE_COLS + 10)] {
        let mut c = [0u64; 9];
        for m in 0..5 {
            let a = 20 * (base_lane + m) + 5 * k;
            for d in 0..5 {
                c[m + d] += fold_m31(acc[a + d]);
            }
        }
        vals[col_idx] = F([
            red_u64(c[0] + 6 * c[5]),
            red_u64(c[1] + c[5] + 6 * c[6]),
            red_u64(c[2] + c[6] + 6 * c[7]),
            red_u64(c[3] + c[7] + 6 * c[8]),
            red_u64(c[4] + c[8]),
        ]);
    }
    let mut dot_lo = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_lo.push(g[j].lo, vals[j]);
        j += 1;
    }
    let lo = dot_lo.finish().add(col0);
    let mut dot_hi = DenseDot::new();
    let mut j = 1usize;
    while j < COLS {
        dot_hi.push(g[j].hi, vals[j]);
        j += 1;
    }
    G::new(lo, dot_hi.finish())
}

/// First-fold column aggregation in Hybrid G.
/// Because rho and proj.circle remain in F, the entire 17-query 42-lane inner loop is
/// unchanged; the final 4 x 30 contraction runs one fibre slot and one F::DenseDot at a time.
#[inline(never)]
pub fn joint_base_g(
    openings: &[u8],
    g: &[G; COLS],
    circle: &[[F; 4]],
) -> Result<[G; 4], Error> {
    const LANES: usize = BASE_COLS + 15;
    let mut raw = aspis_core::r0::heap::filled(20 * LANES, 0u64).map_err(|_| Error::Allocation)?;
    let acc: &mut [u64] = raw.as_mut_slice();
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES_G..(i + 1) * OPENING_BYTES_G];
        let mut l = [0u64; 20];
        for k in 0..4 {
            let c = circle[i][k].0;
            l[5 * k] = c[0] as u64;
            l[5 * k + 1] = c[1] as u64;
            l[5 * k + 2] = c[2] as u64;
            l[5 * k + 3] = c[3] as u64;
            l[5 * k + 4] = c[4] as u64;
        }
        for lane in 0..LANES {
            let (at, stride) = if lane < BASE_COLS + 5 {
                (4 * lane, C1_POINT_BYTES)
            } else {
                (C1_LEAF_BYTES + 4 * (lane - (BASE_COLS + 5)), C2_POINT_BYTES)
            };
            let read = |o: usize| u64::from(u32::from_le_bytes([q[o], q[o + 1], q[o + 2], q[o + 3]]));
            let v0 = read(at);
            let v1 = read(stride + at);
            let v2 = read(2 * stride + at);
            let v3 = read(3 * stride + at);
            let u = v0 + v1;
            let w = v2 + v3;
            let x = v0 + P_U64 - v1;
            let y = v3 + P_U64 - v2;
            let m0 = fold_m31(u + w);
            let m1 = fold_m31(x + y);
            let m2 = fold_m31(u + 2 * P_U64 - w);
            let m3 = fold_m31(x + 2 * P_U64 - y);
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
                *v = fold_m31(*v);
            }
        }
    }
    let mut out = [G::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        out[k] = joint_base_slot_g(acc, g, k);
        k += 1;
    }
    Ok(out)
}

#[inline(always)]
fn cubic_g(alpha: G, h: [G; 4]) -> G {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

#[inline(always)]
fn cubic_gf(alpha: F, h: [G; 4]) -> G {
    h[3].mul_f_add(alpha, h[2]).mul_f_add(alpha, h[1]).mul_f_add(alpha, h[0])
}

/// One F-half (half_idx = 0 for lo, 1 for hi) of the second-fold 5 line sums,
/// keeping a single F::DenseDot live at a time to eliminate SBF register spills.
#[inline(never)]
fn line_sums_half_g(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    half_idx: usize,
) -> [F; 5] {
    const FOLDED_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
    let mut terms = [[F::ZERO; QUERIES]; 5];
    let mut i = 0usize;
    while i < QUERIES {
        let q = &openings[i * OPENING_BYTES_G + FOLDED_OFF..i * OPENING_BYTES_G + FOLDED_OFF + FOLDED_LEAF_BYTES_G];
        let v0 = field_f(q, half_idx);
        let v1 = field_f(q, 2 + half_idx);
        let v2 = field_f(q, 4 + half_idx);
        let v3 = field_f(q, 6 + half_idx);
        let [_, _, lx, ly, _] = geo.inverses[i];
        let u = v0.add(v1);
        let t = v2.add(v3);
        let a = v0.sub(v1).mul_m31(lx);
        let b = v3.sub(v2).mul_m31(ly);
        terms[0][i] = u.add(t);
        terms[1][i] = a.add(b);
        terms[2][i] = u.sub(t);
        terms[3][i] = a.sub(b);
        terms[4][i] = match (queries[i] as usize) & 3 {
            0 => v0,
            1 => v1,
            2 => v2,
            _ => v3,
        };
        i += 1;
    }
    let mut out = [F::ZERO; 5];
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[0][i], line[i][0]); }
    out[0] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[1][i], line[i][0]); }
    out[1] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[2][i], line[i][1]); }
    out[2] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[3][i], line[i][1]); }
    out[3] = d.finish();
    let mut d = DenseDot::new();
    for i in 0..QUERIES { d.push(terms[4][i], w[i]); }
    out[4] = d.finish();
    out
}

/// Second-fold line sums and cubics in Hybrid G (160-B G folded leaves, F line weights).
#[inline(never)]
pub fn line_sums_and_cubic_g(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha: [G; 2],
    merged: [G; 4],
) -> (G, G, G) {
    let lhs1 = cubic_g(alpha[0], merged);
    let lo = line_sums_half_g(openings, queries, geo, w, line, 0);
    let hi = line_sums_half_g(openings, queries, geo, w, line, 1);
    let out = [
        G::new(lo[0], hi[0]),
        G::new(lo[1], hi[1]),
        G::new(lo[2], hi[2]),
        G::new(lo[3], hi[3]),
    ];
    (lhs1, G::new(lo[4], hi[4]), cubic_g(alpha[1], out))
}

/// Alternative 4(a) variant: G folded leaves, F fold challenges alpha0, alpha1.
#[inline(never)]
pub fn line_sums_and_cubic_g_falpha(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha: [F; 2],
    merged: [G; 4],
) -> (G, G, G) {
    let lhs1 = cubic_gf(alpha[0], merged);
    let lo = line_sums_half_g(openings, queries, geo, w, line, 0);
    let hi = line_sums_half_g(openings, queries, geo, w, line, 1);
    let out = [
        G::new(lo[0], hi[0]),
        G::new(lo[1], hi[1]),
        G::new(lo[2], hi[2]),
        G::new(lo[3], hi[3]),
    ];
    (lhs1, G::new(lo[4], hi[4]), cubic_gf(alpha[1], out))
}

#[inline(never)]
pub fn finish_relation_round_f5_ref(round_bytes: &[u8], alpha: F, claim: F) -> F {
    let c0 = field_f(round_bytes, 0);
    let c1 = field_f(round_bytes, 1);
    let c2 = field_f(round_bytes, 2);
    let c3 = field_f(round_bytes, 3);
    let c4 = claim.mul_m31(QUARTER).sub(c0);
    let c5 = field_f(round_bytes, 4);
    let c6 = field_f(round_bytes, 5);
    c6.mul_add(alpha, c5)
        .mul_add(alpha, c4)
        .mul_add(alpha, c3)
        .mul_add(alpha, c2)
        .mul_add(alpha, c1)
        .mul_add(alpha, c0)
}

#[inline(never)]
pub fn finish_relation_round_g(round_bytes: &[u8], alpha: G, claim: G) -> G {
    let c0 = field_g(round_bytes, 0);
    let c1 = field_g(round_bytes, 1);
    let c2 = field_g(round_bytes, 2);
    let c3 = field_g(round_bytes, 3);
    let c4 = claim.mul_m31(QUARTER).sub(c0);
    let c5 = field_g(round_bytes, 4);
    let c6 = field_g(round_bytes, 5);
    c6.mul_add(alpha, c5)
        .mul_add(alpha, c4)
        .mul_add(alpha, c3)
        .mul_add(alpha, c2)
        .mul_add(alpha, c1)
        .mul_add(alpha, c0)
}

#[inline(never)]
pub fn finish_relation_round_gf(round_bytes: &[u8], alpha: F, claim: G) -> G {
    let c0 = field_g(round_bytes, 0);
    let c1 = field_g(round_bytes, 1);
    let c2 = field_g(round_bytes, 2);
    let c3 = field_g(round_bytes, 3);
    let c4 = claim.mul_m31(QUARTER).sub(c0);
    let c5 = field_g(round_bytes, 4);
    let c6 = field_g(round_bytes, 5);
    c6.mul_f_add(alpha, c5)
        .mul_f_add(alpha, c4)
        .mul_f_add(alpha, c3)
        .mul_f_add(alpha, c2)
        .mul_f_add(alpha, c1)
        .mul_f_add(alpha, c0)
}

#[inline(never)]
pub fn final_rounds_f5_ref<H: Digest32>(
    t: &mut TranscriptF5<H>,
    certificate: &[u8],
    start: F,
) -> Result<(F, [F; 6]), Error> {
    let mut current = start;
    let mut r = [F::ZERO; 6];
    for b in 0..6 {
        let bytes = &certificate[40 * b..40 * b + 40];
        let c0 = F::from_le_bytes(&bytes[..20]).ok_or(Error::Parse)?;
        let c2 = F::from_le_bytes(&bytes[20..40]).ok_or(Error::Parse)?;
        r[b] = t.scalar_f(50 + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_add(r[b], c1).mul_add(r[b], c0);
    }
    Ok((current, r))
}

/// Final 6 quadratic sumcheck rounds: G coefficients evaluated at r[b] in F (mixed G * F).
#[inline(never)]
pub fn final_rounds_g<H: Digest32>(
    t: &mut TranscriptF5<H>,
    certificate: &[u8],
    start: G,
) -> Result<(G, [F; 6]), Error> {
    let mut current = start;
    let mut r = [F::ZERO; 6];
    for b in 0..6 {
        let bytes = &certificate[80 * b..80 * b + 80];
        let c0 = G::from_le_bytes(&bytes[..40]).ok_or(Error::Parse)?;
        let c2 = G::from_le_bytes(&bytes[40..80]).ok_or(Error::Parse)?;
        r[b] = t.scalar_f(50 + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_f_add(r[b], c1).mul_f_add(r[b], c0);
    }
    Ok((current, r))
}

#[inline(never)]
pub fn final_message_at_f5_ref(final_message: &[u8], eq: &[F; 64]) -> F {
    let mut dot = DenseDot::new();
    for j in 0..64 {
        dot.push(field_f(final_message, j), eq[j]);
    }
    dot.finish()
}

#[inline(never)]
pub fn final_message_at_g(final_message: &[u8], eq: &[F; 64]) -> G {
    let mut dot_lo = DenseDot::new();
    let mut j = 0usize;
    while j < 64 {
        dot_lo.push(field_f(final_message, 2 * j), eq[j]);
        j += 1;
    }
    let lo = dot_lo.finish();
    let mut dot_hi = DenseDot::new();
    let mut j = 0usize;
    while j < 64 {
        dot_hi.push(field_f(final_message, 2 * j + 1), eq[j]);
        j += 1;
    }
    G::new(lo, dot_hi.finish())
}

/// Factored PointWeightsF5W24::at_table for fold = [alpha0, alpha1] in G,
/// with kappa, r, eq, digits, wide_factors, points all remaining in F.
///
/// Every one of the 8 parts is bilinear in (a[PERM[u]], b[PERM[v]]) over F and carries a
/// common factor of 1/16. We accumulate the single 4x4 matrix M[u][v] in F weighted by
/// kappa^k, then contract against (a, b) in G exactly once at the end.
fn inactive_groups_f_local(eq: &[F; 64]) -> [F; 14] {
    let mut groups = [F::ZERO; 14];
    let mut j = 0;
    while j < 64 {
        let g = S2_INACTIVE_GROUPS[j] as usize;
        groups[g] = groups[g].add(eq[j]);
        j += 1;
    }
    groups
}

#[inline(never)]
fn accum_inactive_and_mask_f(m: &mut [[F; 4]; 4], point: &[F; 10], eq: &[F; 64], k4: F) {
    // Part 0 (kappa^0 = 1): inactive tensor directly into M[u][v] (zero multiplications).
    let groups = inactive_groups_f_local(eq);
    let g4567 = groups[4].add(groups[5]).add(groups[6]).add(groups[7]);
    let s00 = groups[0].add(groups[1]).add(groups[3]).add(g4567).add(groups[11]).add(groups[13]);
    let s12 = groups[1].add(groups[3]).add(g4567).add(groups[10]).add(groups[13]);
    let s13 = groups[1].add(groups[2]).add(g4567).add(groups[9]);
    let s20 = groups[0].add(g4567).add(groups[8]).add(groups[12]);
    let s31 = g4567.add(groups[9]);
    let s32 = groups[1].add(groups[2]).add(groups[3]).add(groups[4]).add(groups[7]).add(groups[8]).add(groups[9]).add(groups[10]).add(groups[11]).add(groups[13]);
    let s33 = groups[0].add(groups[1]).add(groups[2]).add(groups[6]).add(groups[7]).add(groups[8]).add(groups[9]).add(groups[10]).add(groups[11]).add(groups[12]).add(groups[13]);

    m[0][0] = s00;
    m[1][0] = g4567;
    m[2][0] = g4567;
    m[3][0] = g4567;

    m[0][1] = g4567;
    m[1][1] = g4567;
    m[2][1] = s12;
    m[3][1] = s13;

    m[0][2] = s20;
    m[1][2] = g4567;
    m[2][2] = g4567;
    m[3][2] = g4567;

    m[0][3] = g4567;
    m[1][3] = s31;
    m[2][3] = s32;
    m[3][3] = s33;

    // Part 4 (kappa^4): point mask weight directly into M[u][v] (for 4*v + u < 14).
    let mut i = 0;
    while i < 10 {
        let x = point[i];
        let x2 = x.square();
        let x4 = x2.square();
        let x8 = x4.square();
        let x12 = x4.mul(x8);
        let slot = if i < 8 { 4 + 2 * i } else { 44 + 2 * i };
        let p0 = eq[slot].add(eq[slot + 1].mul(x12.mul(x2))).mul(k4);
        let p1 = p0.mul(x);
        let p2 = p1.mul(x);
        let p3 = p2.mul(x);
        m[0][0] = m[0][0].add(p0);
        m[1][0] = m[1][0].add(p1);
        m[2][0] = m[2][0].add(p2);
        m[3][0] = m[3][0].add(p3);
        m[0][1] = m[0][1].add(p0.mul(x4));
        m[1][1] = m[1][1].add(p1.mul(x4));
        m[2][1] = m[2][1].add(p2.mul(x4));
        m[3][1] = m[3][1].add(p3.mul(x4));
        m[0][2] = m[0][2].add(p0.mul(x8));
        m[1][2] = m[1][2].add(p1.mul(x8));
        m[2][2] = m[2][2].add(p2.mul(x8));
        m[3][2] = m[3][2].add(p3.mul(x8));
        m[0][3] = m[0][3].add(p0.mul(x12));
        m[1][3] = m[1][3].add(p1.mul(x12));
        i += 1;
    }
}

pub struct PointWeightsView<'a> {
    pub wide_factors: &'a [F],
    pub points: &'a [[F; 10]; 3],
}

#[inline(never)]
pub fn point_weights_new_parts(alpha: [F; 10], z: &[QuinticCirclePoint; 3]) -> Result<(Vec<F>, [[F; 10]; 3]), Error> {
    use aspis_core::field::quintic::double_x_f;
    use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};
    let mut wide_factors = aspis_core::r0::heap::filled(60, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut k = 0;
    while k < 3 {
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
    Ok((wide_factors, [alpha, successor_point_f(&alpha), xor12_point_f(&alpha)]))
}

#[inline(never)]
pub fn at_table_g(
    wide_factors: &[F],
    points: &[[F; 10]; 3],
    fold: [G; 2],
    kappa: F,
    r: [F; 6],
    eq: &[F; 64],
    digits: &[[F; 4]; 3],
) -> G {
    let kpow = powers_f::<8>(kappa);
    let mut m = [[F::ZERO; 4]; 4];
    accum_inactive_and_mask_f(&mut m, &points[0], eq, kpow[4]);

    // Parts 5, 6, 7 (3 OOD points): pure-F outer products accumulated into M[u][v].
    let mut k = 0;
    while k < 3 {
        let base = 20 * k;
        let mut prod_f = F::ONE;
        let mut d = 0;
        while d < 3 {
            let off = base + 4 * (d + 2);
            let dot = digits[d][0]
                .add(digits[d][1].mul(wide_factors[off + 1]))
                .add(digits[d][2].mul(wide_factors[off + 2]))
                .add(digits[d][3].mul(wide_factors[off + 3]));
            prod_f = if d == 0 { dot } else { prod_f.mul(dot) };
            d += 1;
        }
        let sc = prod_f.mul(kpow[5 + k]);
        let u1 = wide_factors[base + 1];
        let u2 = wide_factors[base + 2];
        let u3 = wide_factors[base + 3];
        let sv = [
            sc,
            sc.mul(wide_factors[base + 5]),
            sc.mul(wide_factors[base + 6]),
            sc.mul(wide_factors[base + 7]),
        ];
        let mut v = 0;
        while v < 4 {
            let t = sv[v];
            m[0][v] = m[0][v].add(t);
            m[1][v] = m[1][v].add(u1.mul(t));
            m[2][v] = m[2][v].add(u2.mul(t));
            m[3][v] = m[3][v].add(u3.mul(t));
            v += 1;
        }
        k += 1;
    }

    // Parts 1, 2, 3 (2 semantic points): pure-F bilinear coefficients in PERM basis.
    let scale_vec_f = |q: &[F; 10], d: usize| -> [F; 4] {
        let x = q[9 - 2 * TAU[d]];
        let y = q[8 - 2 * TAU[d]];
        let xy = x.mul(y);
        let c2 = y.sub(xy);
        [F::ONE.sub(x).sub(c2), x.sub(xy), c2, xy]
    };
    let factors = r.map(|t| t.add(t).sub(F::ONE));
    let mut k = 0;
    while k < 2 {
        let q = &points[k];
        let mut product_f = F::ONE;
        let mut flipped_f = F::ZERO;
        let mut i = 0;
        while i < 6 {
            let x = q[9 - 2 * TAU[2 + i / 2] - i % 2];
            let weight = F::ONE.sub(r[i]).add(x.mul(factors[i]));
            if k == 0 && i >= 4 {
                if i == 4 {
                    flipped_f = product_f;
                }
                flipped_f = flipped_f.mul(F::ONE.sub(weight));
            }
            product_f = if i == 0 { weight } else { product_f.mul(weight) };
            i += 1;
        }
        let sc = if k == 0 {
            product_f.mul(kpow[1]).add(flipped_f.mul(kpow[3]))
        } else {
            product_f.mul(kpow[2])
        };
        let uu = scale_vec_f(q, 0);
        let vv = scale_vec_f(q, 1);
        let sv = [sc.mul(vv[0]), sc.mul(vv[1]), sc.mul(vv[2]), sc.mul(vv[3])];
        let mut v = 0;
        while v < 4 {
            let t = sv[v];
            m[0][v] = m[0][v].add(uu[0].mul(t));
            m[1][v] = m[1][v].add(uu[1].mul(t));
            m[2][v] = m[2][v].add(uu[2].mul(t));
            m[3][v] = m[3][v].add(uu[3].mul(t));
            v += 1;
        }
        k += 1;
    }

    // Single G contraction over the 4x4 matrix M[u][v]: 4 + 3 = 7 G::mul, 12 G::mul_f.
    let a = powers_g::<4>(fold[0]);
    let b = powers_g::<4>(fold[1]);
    let a1 = a[PERM[1]];
    let a2 = a[PERM[2]];
    let a3 = a[PERM[3]];
    let mut r_row = [G::ZERO; 4];
    let mut v = 0;
    while v < 4 {
        r_row[v] = a1
            .mul_f(m[1][v])
            .add(a2.mul_f(m[2][v]))
            .add(a3.mul_f(m[3][v]))
            .add_f(m[0][v]);
        v += 1;
    }
    let total = r_row[0]
        .add(r_row[1].mul(b[PERM[1]]))
        .add(r_row[2].mul(b[PERM[2]]))
        .add(r_row[3].mul(b[PERM[3]]));
    total.mul_m31(QUARTER.mul(QUARTER))
}

#[inline(never)]
pub fn scan_words_canonical_slice(slice: &[u8]) -> bool {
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
}

#[inline(never)]
pub fn hash_folded_leaves_f<H: Digest32>(hash: H, leaves: &[u8], salts: &[[u8; 32]; QUERIES]) -> [u8; 32] {
    let mut acc = [0u8; 32];
    for i in 0..QUERIES {
        let d = private_leaf_hash_with_digest(
            hash,
            0x72,
            &leaves[i * FOLDED_LEAF_BYTES..(i + 1) * FOLDED_LEAF_BYTES],
            &salts[i],
        );
        acc[0] ^= d[0];
        acc[31] ^= d[31];
    }
    acc
}

#[inline(never)]
pub fn hash_folded_leaves_g<H: Digest32>(hash: H, leaves: &[u8], salts: &[[u8; 32]; QUERIES]) -> [u8; 32] {
    let mut acc = [0u8; 32];
    for i in 0..QUERIES {
        let d = private_leaf_hash_with_digest(
            hash,
            0x72,
            &leaves[i * FOLDED_LEAF_BYTES_G..(i + 1) * FOLDED_LEAF_BYTES_G],
            &salts[i],
        );
        acc[0] ^= d[0];
        acc[31] ^= d[31];
    }
    acc
}

/// Re-export helper so diagnostics can call F baseline cleanly.
pub fn call_f_baselines(
    openings_f: &[u8],
    g_f: &[F; COLS],
    circle: &[[F; 4]],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha_f: [F; 2],
) -> Result<(F, F, F), Error> {
    let merged = joint_base_f5(openings_f, g_f, circle)?;
    Ok(line_sums_and_cubic_f5(openings_f, queries, geo, w, line, alpha_f, merged))
}

pub fn call_point_weights_f_ref(
    alpha: [F; 10],
    z: &[QuinticCirclePoint; 3],
    fold: [F; 2],
    kappa: F,
    r: [F; 6],
    eq: &[F; 64],
    digits: &[[F; 4]; 3],
) -> Result<F, Error> {
    let pw = PointWeightsF5W24::new(alpha, z)?;
    Ok(pw.at_table(fold, kappa, r, eq, digits))
}
'''


CA_DIFF_RS = r'''//! Native release differential test for G = F[Y]/(Y^2 + 1) arithmetic and
//! every Hybrid G verifier section against independent reference implementations.

use aspis_core::field::decic::{gamma_sample_g, ordinary_sample_g, Decic as G, DenseDotGF};
use aspis_core::field::quintic::{
    circle_point_from_param_f, ordinary_sample_f, Quintic as F, QuinticCirclePoint, P_U32,
};
use aspis_core::field::M31;
use aspis_core::Digest32;
use aspis_r1_cost_probe::ca_proto::{
    at_table_g, batch_parts_and_horner_g_commuted, batch_parts_and_horner_g_naive,
    finish_relation_round_g, finish_relation_round_gf, final_message_at_g, final_rounds_g,
    joint_base_g, line_sums_and_cubic_g, point_weights_new_parts, powers_g, sample_ood_f_simul,
    FOLDED_LEAF_BYTES_G, OPENING_BYTES_G,
};
use aspis_r1_cost_probe::f5w24_format::{
    BASE_COLS, C1_LEAF_BYTES, C1_POINT_BYTES, C2_LEAF_BYTES, C2_POINT_BYTES, COLS, QUERIES,
};
use aspis_r1_cost_probe::f5w24_one_tx::QueryGeometryF5;
use aspis_r1_cost_probe::f5w24_verify::TranscriptF5;
use aspis_r1_cost_probe::f5w24_weights::PointWeightsF5W24;
use aspis_r1_cost_probe::weights::{PERM, QUARTER};
use sha2::{Digest, Sha256};

#[derive(Clone, Copy)]
struct HostSha;
impl Digest32 for HostSha {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for p in parts {
            h.update(p);
        }
        h.finalize().into()
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn limb(&mut self) -> u32 {
        (self.next() >> 33) as u32 % P_U32
    }
    fn m31(&mut self) -> M31 {
        M31(self.limb())
    }
    fn f(&mut self) -> F {
        F([self.limb(), self.limb(), self.limb(), self.limb(), self.limb()])
    }
    fn g(&mut self) -> G {
        G::new(self.f(), self.f())
    }
}

fn ref_f_mul(a: F, b: F) -> F {
    let p = P_U32 as i128;
    let mut c = [0i128; 9];
    for i in 0..5 {
        for j in 0..5 {
            c[i + j] += (a.0[i] as i128) * (b.0[j] as i128);
        }
    }
    // mod X^5 - X - 6
    let r = [
        (c[0] + 6 * c[5]).rem_euclid(p) as u32,
        (c[1] + c[5] + 6 * c[6]).rem_euclid(p) as u32,
        (c[2] + c[6] + 6 * c[7]).rem_euclid(p) as u32,
        (c[3] + c[7] + 6 * c[8]).rem_euclid(p) as u32,
        (c[4] + c[8]).rem_euclid(p) as u32,
    ];
    F(r)
}

fn ref_g_mul(a: G, b: G) -> G {
    // (a0 + a1*Y)(b0 + b1*Y) mod (Y^2 + 1) = (a0*b0 - a1*b1) + (a0*b1 + a1*b0)*Y
    let lo = ref_f_mul(a.lo, b.lo).sub(ref_f_mul(a.hi, b.hi));
    let hi = ref_f_mul(a.lo, b.hi).add(ref_f_mul(a.hi, b.lo));
    G { lo, hi }
}

fn main() {
    let mut rng = Rng(0xca_2026_1214);

    // 1. 10,000 cases of G primitives including extremal limbs (0, 1, P-1)
    let extremal = [
        G::ZERO,
        G::ONE,
        G::Y,
        G::new(F([P_U32 - 1; 5]), F([P_U32 - 1; 5])),
        G::new(F([P_U32 - 1, 0, P_U32 - 1, 0, P_U32 - 1]), F([0, P_U32 - 1, 0, P_U32 - 1, 0])),
    ];
    for &a in &extremal {
        for &b in &extremal {
            assert_eq!(a.mul(b), ref_g_mul(a, b));
            assert_eq!(a.square(), ref_g_mul(a, a));
            for &c in &extremal {
                assert_eq!(a.mul_add(b, c), ref_g_mul(a, b).add(c));
            }
        }
    }
    for _ in 0..10_000 {
        let a = rng.g();
        let b = rng.g();
        let c = rng.g();
        let f = rng.f();
        let m = rng.m31();
        assert_eq!(a.mul(b), ref_g_mul(a, b));
        assert_eq!(a.mul_add(b, c), ref_g_mul(a, b).add(c));
        assert_eq!(a.square(), ref_g_mul(a, a));
        assert_eq!(a.mul_f(f), ref_g_mul(a, G::from_f(f)));
        assert_eq!(a.mul_f_add(f, c), ref_g_mul(a, G::from_f(f)).add(c));
        assert_eq!(a.mul_m31(m), ref_g_mul(a, G::from_m31(m)));
    }
    // Check Y^2 == -1
    assert_eq!(G::Y.square(), G::ONE.neg());
    println!("G primitives (10,000 random + extremal): passed");

    // 2. DenseDotGF up to 256 terms including extremal
    for len in [1usize, 17, 29, 64, 256] {
        let mut dot = DenseDotGF::new();
        let mut want = G::ZERO;
        for _ in 0..len {
            let g = rng.g();
            let f = rng.f();
            dot.push(g, f);
            want = want.add(ref_g_mul(g, G::from_f(f)));
        }
        assert_eq!(dot.finish(), want);
    }
    // Check gamma_sample_g never returns zero across 1,000 random blocks
    for _ in 0..1000 {
        let mut b0 = [0u8; 32];
        let mut b1 = [0u8; 32];
        for i in 0..4 {
            b0[8 * i..8 * (i + 1)].copy_from_slice(&rng.next().to_le_bytes());
            b1[8 * i..8 * (i + 1)].copy_from_slice(&rng.next().to_le_bytes());
        }
        let g = gamma_sample_g(&b0, &b1);
        assert_ne!(g, G::ZERO);
        assert_ne!(g.lo, F::ZERO);
        let _ = ordinary_sample_g(&b0, &b1);
    }
    println!("DenseDotGF and G samplers: passed");

    // 3. Commuted vs naive batch_parts_and_horner_g (100 cases, both powers and affine)
    for case in 0..100 {
        let g = if case % 2 == 0 {
            powers_g::<COLS>(rng.g())
        } else {
            let mut arr = [G::ZERO; COLS];
            arr[0] = G::ONE;
            for j in 1..COLS {
                arr[j] = rng.g();
            }
            arr
        };
        let values: Vec<F> = (0..4 * COLS).map(|_| rng.f()).collect();
        let ep0: Vec<F> = (0..COLS).map(|_| rng.f()).collect();
        let ep1: Vec<F> = (0..COLS).map(|_| rng.f()).collect();
        let mut y2_bytes = [0u8; COLS * 20];
        for j in 0..COLS {
            y2_bytes[20 * j..20 * (j + 1)].copy_from_slice(&rng.f().to_le_bytes());
        }
        let inactive = rng.g();
        let kappa = rng.f();
        let got_naive = batch_parts_and_horner_g_naive(&g, &values, &ep0, &ep1, &y2_bytes, inactive, kappa);
        let got_comm = batch_parts_and_horner_g_commuted(&g, &values, &ep0, &ep1, &y2_bytes, inactive, kappa);
        assert_eq!(got_comm, got_naive, "batch_parts_and_horner_g case {case}");
    }
    println!("batch_parts_and_horner_g commuted == naive (100 cases): passed");

    // 4. joint_base_g vs direct naive G column folding (20 cases)
    for case in 0..20 {
        let mut g = [G::ZERO; COLS];
        g[0] = G::ONE;
        for j in 1..COLS {
            g[j] = rng.g();
        }
        let mut openings = vec![0u8; QUERIES * OPENING_BYTES_G];
        for i in 0..QUERIES {
            let q = &mut openings[i * OPENING_BYTES_G..(i + 1) * OPENING_BYTES_G];
            for chunk in q[..C1_LEAF_BYTES + C2_LEAF_BYTES].chunks_exact_mut(4) {
                chunk.copy_from_slice(&rng.limb().to_le_bytes());
            }
        }
        let circle: Vec<[F; 4]> = (0..QUERIES).map(|_| [rng.f(), rng.f(), rng.f(), rng.f()]).collect();
        let got = joint_base_g(&openings, &g, &circle).unwrap();
        let mut want = [G::ZERO; 4];
        for i in 0..QUERIES {
            let q = &openings[i * OPENING_BYTES_G..(i + 1) * OPENING_BYTES_G];
            let mut cols = [[F::ZERO; 4]; COLS];
            for s in 0..4 {
                for j in 0..BASE_COLS {
                    let off = s * C1_POINT_BYTES + 4 * j;
                    let v = u32::from_le_bytes(q[off..off + 4].try_into().unwrap());
                    cols[j][s] = F::from_m31(M31(v));
                }
                let d_off = s * C1_POINT_BYTES + 4 * BASE_COLS;
                cols[29][s] = F::from_le_bytes(&q[d_off..d_off + 20]).unwrap();
                let h1_off = C1_LEAF_BYTES + s * C2_POINT_BYTES;
                cols[27][s] = F::from_le_bytes(&q[h1_off..h1_off + 20]).unwrap();
                cols[28][s] = F::from_le_bytes(&q[h1_off + 20..h1_off + 40]).unwrap();
            }
            for j in 0..COLS {
                let [v0, v1, v2, v3] = cols[j];
                let u = v0.add(v1);
                let t = v2.add(v3);
                let a = v0.sub(v1);
                let b = v3.sub(v2);
                let fvals = [u.add(t), a.add(b), u.sub(t), a.sub(b)];
                for k in 0..4 {
                    want[k] = want[k].add(g[j].mul_f(circle[i][k].mul(fvals[k])));
                }
            }
        }
        assert_eq!(got, want, "joint_base_g case {case}");
    }
    println!("joint_base_g (20 cases): passed");

    // 5. line_sums_and_cubic_g vs naive G folding (20 cases)
    for case in 0..20 {
        let mut openings = vec![0u8; QUERIES * OPENING_BYTES_G];
        const FOFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
        for i in 0..QUERIES {
            let q = &mut openings[i * OPENING_BYTES_G + FOFF..i * OPENING_BYTES_G + FOFF + FOLDED_LEAF_BYTES_G];
            for chunk in q.chunks_exact_mut(4) {
                chunk.copy_from_slice(&rng.limb().to_le_bytes());
            }
        }
        let queries: [u32; QUERIES] = core::array::from_fn(|_| (rng.next() as u32) & 0x00ff_ffff);
        let inverses: Vec<[M31; 5]> = (0..QUERIES).map(|_| core::array::from_fn(|_| rng.m31())).collect();
        let line_z: Vec<M31> = (0..QUERIES).map(|_| rng.m31()).collect();
        let geo = QueryGeometryF5 { inverses: inverses.clone(), line_z };
        let w: [F; QUERIES] = core::array::from_fn(|_| rng.f());
        let line: Vec<[F; 2]> = (0..QUERIES)
            .map(|i| {
                let r = w[i].mul_m31(QUARTER);
                [r, r.mul_m31(inverses[i][4])]
            })
            .collect();
        let alpha = [rng.g(), rng.g()];
        let merged = [rng.g(), rng.g(), rng.g(), rng.g()];
        let (got_l1, got_r1, got_r2) = line_sums_and_cubic_g(&openings, &queries, &geo, &w, &line, alpha, merged);
        let a0 = powers_g::<4>(alpha[0]);
        let a1 = powers_g::<4>(alpha[1]);
        let want_l1 = merged[0].add(merged[1].mul(a0[1])).add(merged[2].mul(a0[2])).add(merged[3].mul(a0[3]));
        assert_eq!(got_l1, want_l1, "lhs1 case {case}");
        let mut s = [G::ZERO; 4];
        let mut r1 = G::ZERO;
        for i in 0..QUERIES {
            let q = &openings[i * OPENING_BYTES_G + FOFF..i * OPENING_BYTES_G + FOFF + FOLDED_LEAF_BYTES_G];
            let v: [G; 4] = core::array::from_fn(|j| G::from_le_bytes(&q[40 * j..40 * (j + 1)]).unwrap());
            let [_, _, lx, ly, _] = inverses[i];
            let u = v[0].add(v[1]);
            let t = v[2].add(v[3]);
            let a = v[0].sub(v[1]).mul_m31(lx);
            let b = v[3].sub(v[2]).mul_m31(ly);
            s[0] = s[0].add(u.add(t).mul_f(line[i][0]));
            s[1] = s[1].add(a.add(b).mul_f(line[i][0]));
            s[2] = s[2].add(u.sub(t).mul_f(line[i][1]));
            s[3] = s[3].add(a.sub(b).mul_f(line[i][1]));
            r1 = r1.add(v[(queries[i] as usize) & 3].mul_f(w[i]));
        }
        let want_r2 = s[0].add(s[1].mul(a1[1])).add(s[2].mul(a1[2])).add(s[3].mul(a1[3]));
        assert_eq!(got_r1, r1, "rhs1 case {case}");
        assert_eq!(got_r2, want_r2, "rhs2 case {case}");
    }
    println!("line_sums_and_cubic_g (20 cases): passed");

    // 6. Factored at_table_g against brute-force 1024-entry dual_raw in G (20 cases)
    for case in 0..20 {
        let alpha_pt: [F; 10] = core::array::from_fn(|_| rng.f());
        let mut z = [QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3];
        for k in 0..3 {
            loop {
                let t = rng.f();
                if let Some(pt) = circle_point_from_param_f(t) {
                    z[k] = pt;
                    break;
                }
            }
        }
        let fold = [rng.g(), rng.g()];
        let kappa = rng.f();
        let r: [F; 6] = core::array::from_fn(|_| rng.f());
        let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
            let (a, b) = (r[2 * d], r[2 * d + 1]);
            let ab = a.mul(b);
            [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
        });
        let mut eq = [F::ZERO; 64];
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
        let (wf, pts) = point_weights_new_parts(alpha_pt, &z).unwrap();
        let got = at_table_g(&wf, &pts, fold, kappa, r, &eq, &digits);

        // Brute force using PointWeightsF5W24::materialize (1024 entries in F)
        // folded by powers_g(fold[0]), powers_g(fold[1]) and summed against eq[0..64]!
        let pw = PointWeightsF5W24::new(alpha_pt, &z).unwrap();
        let raw_w = pw.materialize(kappa);
        let ap0 = powers_g::<4>(fold[0]);
        let ap1 = powers_g::<4>(fold[1]);
        let q2 = QUARTER.mul(QUARTER);
        let mut want = G::ZERO;
        for j in 0..64 {
            let mut dual = G::ZERO;
            for s in 0..16 {
                let c = ap0[PERM[s % 4]].mul(ap1[PERM[s / 4]]).mul_f(raw_w[16 * j + s]);
                dual = dual.add(c);
            }
            dual = dual.mul_m31(q2);
            want = want.add(dual.mul_f(eq[j]));
        }
        assert_eq!(got, want, "at_table_g case {case}");
    }
    println!("PointWeights at_table_g == brute-force 1024-entry dual fold (20 cases): passed");

    // 7. Relation rounds, final rounds, final_message_at_g, simultaneous OOD
    {
        let claim = rng.g();
        let alpha = rng.g();
        let alpha_f = rng.f();
        let c: [G; 6] = core::array::from_fn(|_| rng.g());
        let mut bytes = [0u8; 240];
        for i in 0..6 {
            bytes[40 * i..40 * (i + 1)].copy_from_slice(&c[i].to_le_bytes());
        }
        let c4 = claim.mul_m31(QUARTER).sub(c[0]);
        let poly = [c[0], c[1], c[2], c[3], c4, c[4], c[5]];
        let mut want = G::ZERO;
        let mut ap = G::ONE;
        for coeff in poly {
            want = want.add(coeff.mul(ap));
            ap = ap.mul(alpha);
        }
        assert_eq!(finish_relation_round_g(&bytes, alpha, claim), want);

        let mut want_f = G::ZERO;
        let mut afp = F::ONE;
        for coeff in poly {
            want_f = want_f.add(coeff.mul_f(afp));
            afp = afp.mul(alpha_f);
        }
        assert_eq!(finish_relation_round_gf(&bytes, alpha_f, claim), want_f);

        let mut cert = [0u8; 480];
        for i in 0..12 {
            cert[40 * i..40 * (i + 1)].copy_from_slice(&rng.g().to_le_bytes());
        }
        let mut t1 = TranscriptF5::resume(HostSha, [7u8; 32]);
        let (cur, _r) = final_rounds_g(&mut t1, &cert, claim).unwrap();
        assert_ne!(cur, G::ZERO);

        let mut fm = [0u8; 64 * 40];
        let mut eq = [F::ZERO; 64];
        let mut want_fm = G::ZERO;
        for j in 0..64 {
            let v = rng.g();
            fm[40 * j..40 * (j + 1)].copy_from_slice(&v.to_le_bytes());
            eq[j] = rng.f();
            want_fm = want_fm.add(v.mul_f(eq[j]));
        }
        assert_eq!(final_message_at_g(&fm, &eq), want_fm);

        let r27 = vec![1u8; 2405];
        let (pts, st) = sample_ood_f_simul([9u8; 32], &r27, HostSha).unwrap();
        assert_ne!(pts[0], pts[1]);
        assert_ne!(pts[0], pts[2]);
        assert_ne!(pts[1], pts[2]);
        assert_ne!(st, [0u8; 32]);
        let _ = ordinary_sample_f(&st);
    }
    println!("Relation rounds, final rounds, final_message_at_g, simultaneous OOD: passed");
    println!("ALL HYBRID G DIFFERENTIAL TESTS PASSED");
}
'''


CA_PROVER_BENCH_RS = r'''//! Single-threaded native prover benchmark comparing whole-domain (2^24 fibres)
//! opening folding and commitment in F vs Hybrid G = F[Y]/(Y^2 + 1), for both
//! 4-ary (F5H-A4T) and binary (F5H-A2T) Merkle trees, plus C1/C2 reference cost.

use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{Quintic as F, P_U32};
use aspis_core::field::M31;
use aspis_core::r0::domain::{self, FibreIndex, Point};
use aspis_core::r0::heap::filled;
use aspis_core::r0::FIBRE_COUNT;
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use aspis_r1_cost_probe::ca_proto::{powers_g, FOLDED_LEAF_BYTES_G};
use aspis_r1_cost_probe::f5w24_format::{COLS, FOLDED_LEAF_BYTES};
use aspis_r1_cost_probe::f5w24_weights::powers_f;
use sha2::{Digest, Sha256};
use std::time::Instant;

const BLOCK: usize = 1 << 18;

#[derive(Clone, Copy)]
struct HostSha;
impl Digest32 for HostSha {
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        let mut h = Sha256::new();
        for p in parts {
            h.update(p);
        }
        h.finalize().into()
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn limb(&mut self) -> u32 {
        (self.next() >> 33) as u32 % P_U32
    }
    fn f(&mut self) -> F {
        F([self.limb(), self.limb(), self.limb(), self.limb(), self.limb()])
    }
    fn g(&mut self) -> G {
        G::new(self.f(), self.f())
    }
}

struct Domain {
    levels: Vec<Vec<M31>>,
}

impl Domain {
    fn new() -> Self {
        let mut first = filled(FIBRE_COUNT, M31::ZERO).unwrap();
        for u in 0..FIBRE_COUNT {
            let pt: Point<M31> = domain::fibre_point(FibreIndex::new(u).unwrap());
            first[u] = pt.x.mul(pt.x).double().sub(M31::ONE);
        }
        let mut levels = Vec::with_capacity(9);
        levels.push(first);
        for d in 0..8 {
            let prev = &levels[d];
            let mut next = filled(prev.len() / 2, M31::ZERO).unwrap();
            for j in 0..next.len() {
                next[j] = prev[2 * j].mul(prev[2 * j]).double().sub(M31::ONE);
            }
            levels.push(next);
        }
        Self { levels }
    }

    fn slice_block(&self, start: usize, end: usize) -> Self {
        let mut levels = Vec::with_capacity(9);
        for (depth, level) in self.levels.iter().enumerate() {
            levels.push(level[start >> depth..end >> depth].to_vec());
        }
        Self { levels }
    }

    /// Evaluate 256-coeff F polynomial over M31 line domain using exact F::mul_m31.
    fn eval_f_m31(&self, coeffs: &[F], depth: usize) -> Vec<F> {
        let count = self.levels[depth].len();
        if coeffs.len() == 1 {
            return vec![coeffs[0]; count];
        }
        let half = coeffs.len() / 2;
        let mut even = Vec::with_capacity(half);
        let mut odd = Vec::with_capacity(half);
        for j in 0..half {
            even.push(coeffs[2 * j]);
            odd.push(coeffs[2 * j + 1]);
        }
        let a = self.eval_f_m31(&even, depth + 1);
        let b = self.eval_f_m31(&odd, depth + 1);
        let mut out = vec![F::ZERO; count];
        let lvl = &self.levels[depth];
        for j in 0..count {
            out[j] = a[j >> 1].add(b[j >> 1].mul_m31(lvl[j]));
        }
        out
    }

    /// Evaluate 256-coeff F polynomial using F::mul(from_m31) (exact f5w24_prover CodeField path).
    fn eval_f_generic(&self, coeffs: &[F], depth: usize) -> Vec<F> {
        let count = self.levels[depth].len();
        if coeffs.len() == 1 {
            return vec![coeffs[0]; count];
        }
        let half = coeffs.len() / 2;
        let mut even = Vec::with_capacity(half);
        let mut odd = Vec::with_capacity(half);
        for j in 0..half {
            even.push(coeffs[2 * j]);
            odd.push(coeffs[2 * j + 1]);
        }
        let a = self.eval_f_generic(&even, depth + 1);
        let b = self.eval_f_generic(&odd, depth + 1);
        let mut out = vec![F::ZERO; count];
        let lvl = &self.levels[depth];
        for j in 0..count {
            out[j] = a[j >> 1].add(b[j >> 1].mul(F::from_m31(lvl[j])));
        }
        out
    }

    /// Evaluate 256-coeff G polynomial over M31 line domain using exact G::mul_m31.
    fn eval_g_m31(&self, coeffs: &[G], depth: usize) -> Vec<G> {
        let count = self.levels[depth].len();
        if coeffs.len() == 1 {
            return vec![coeffs[0]; count];
        }
        let half = coeffs.len() / 2;
        let mut even = Vec::with_capacity(half);
        let mut odd = Vec::with_capacity(half);
        for j in 0..half {
            even.push(coeffs[2 * j]);
            odd.push(coeffs[2 * j + 1]);
        }
        let a = self.eval_g_m31(&even, depth + 1);
        let b = self.eval_g_m31(&odd, depth + 1);
        let mut out = vec![G::ZERO; count];
        let lvl = &self.levels[depth];
        for j in 0..count {
            out[j] = a[j >> 1].add(b[j >> 1].mul_m31(lvl[j]));
        }
        out
    }
}

fn build_tree_4ary(mut cur: Vec<[u8; 32]>) -> [u8; 32] {
    let prefix = [0x52u8, 4];
    for _ in 0..12 {
        let mut next = Vec::with_capacity(cur.len() / 4);
        for g in cur.chunks_exact(4) {
            next.push(HostSha.digest(&[&prefix, &g[0], &g[1], &g[2], &g[3]]));
        }
        cur = next;
    }
    cur[0]
}

fn build_tree_2ary(mut cur: Vec<[u8; 32]>) -> [u8; 32] {
    let prefix = [0x52u8, 2];
    for _ in 0..24 {
        let mut next = Vec::with_capacity(cur.len() / 2);
        for g in cur.chunks_exact(2) {
            next.push(HostSha.digest(&[&prefix, &g[0], &g[1]]));
        }
        cur = next;
    }
    cur[0]
}

fn main() {
    let mut rng = Rng(0x2026_1214_cafe);
    let t_dom = Instant::now();
    let domain = Domain::new();
    let dom_ms = t_dom.elapsed().as_secs_f64() * 1000.0;
    println!("domain_init_ms={dom_ms:.2}");

    // Derive deterministic 2^24 salts (32 B each = 512 MiB)
    let mut salts = vec![[0u8; 32]; FIBRE_COUNT];
    for (u, s) in salts.iter_mut().enumerate() {
        s[..8].copy_from_slice(&(u as u64).to_le_bytes());
    }

    let q1_f: Vec<F> = (0..256).map(|_| rng.f()).collect();
    let q1_g: Vec<G> = (0..256).map(|_| rng.g()).collect();

    // Small coefficient batching + fold timing (microseconds; run 1000x for precision)
    let all_coeffs: Vec<[F; 1024]> = (0..COLS)
        .map(|_| core::array::from_fn(|_| rng.f()))
        .collect();
    let gf_p = powers_f::<COLS>(rng.f());
    let gg_p = powers_g::<COLS>(rng.g());
    let a0_f = rng.f();
    let a0_g = rng.g();

    let t0 = Instant::now();
    let mut sink_f = F::ZERO;
    for _ in 0..1000 {
        let mut q = [F::ZERO; 1024];
        for j in 0..1024 {
            let mut acc = all_coeffs[0][j];
            for l in 1..COLS {
                acc = acc.add(gf_p[l].mul(all_coeffs[l][j]));
            }
            q[j] = acc;
        }
        let mut q1 = [F::ZERO; 256];
        for j in 0..256 {
            q1[j] = q[4 * j + 3].mul_add(a0_f, q[4 * j + 2]).mul_add(a0_f, q[4 * j + 1]).mul_add(a0_f, q[4 * j]);
        }
        sink_f = sink_f.add(q1[0]);
    }
    let coeff_f_ms = t0.elapsed().as_secs_f64();

    let t0 = Instant::now();
    let mut sink_g = G::ZERO;
    for _ in 0..1000 {
        let mut q = [G::ZERO; 1024];
        for j in 0..1024 {
            let mut acc = G::from_f(all_coeffs[0][j]);
            for l in 1..COLS {
                acc = acc.add(gg_p[l].mul_f(all_coeffs[l][j]));
            }
            q[j] = acc;
        }
        let mut q1 = [G::ZERO; 256];
        for j in 0..256 {
            q1[j] = q[4 * j + 3].mul_add(a0_g, q[4 * j + 2]).mul_add(a0_g, q[4 * j + 1]).mul_add(a0_g, q[4 * j]);
        }
        sink_g = sink_g.add(q1[0]);
    }
    let coeff_g_ms = t0.elapsed().as_secs_f64();
    println!("coeff_batch_fold_f_ms={coeff_f_ms:.4} coeff_batch_fold_g_ms={coeff_g_ms:.4} sink={:?}/{:?}", sink_f.0[0], sink_g.lo.0[0]);

    // 1. Whole-domain folded evaluation + leaf hashing in F (exact f5w24_prover generic CodeField path)
    let t0 = Instant::now();
    let mut leaves_f = vec![[0u8; 32]; FIBRE_COUNT];
    let mut eval_f_gen_s = 0.0;
    let mut hash_f_s = 0.0;
    let zero_f = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let te = Instant::now();
        let word = part.eval_f_generic(&q1_f, 0);
        eval_f_gen_s += te.elapsed().as_secs_f64();
        let th = Instant::now();
        let mut buf = [0u8; FOLDED_LEAF_BYTES];
        for local_u in 0..(BLOCK / 4) {
            let u = (start / 4) + local_u;
            for s in 0..4 {
                buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
            }
            leaves_f[u] = private_leaf_hash_with_digest(HostSha, 0x72, &buf, &salts[u]);
        }
        hash_f_s += th.elapsed().as_secs_f64();
    }
    let thz = Instant::now();
    for u in (1usize << 22)..FIBRE_COUNT {
        leaves_f[u] = private_leaf_hash_with_digest(HostSha, 0x72, &zero_f, &salts[u]);
    }
    let hash_zero_f_s = thz.elapsed().as_secs_f64();
    let total_f_gen_leaves_s = t0.elapsed().as_secs_f64();

    // 2. Whole-domain folded evaluation in F using scalar F::mul_m31 (apples-to-apples optimized F)
    let mut eval_f_m31_s = 0.0;
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {
        let part = domain.slice_block(start, start + BLOCK);
        let te = Instant::now();
        let word = part.eval_f_m31(&q1_f, 0);
        eval_f_m31_s += te.elapsed().as_secs_f64();
        std::hint::black_box(word[0]);
    }

    // 3. Tree build timing (4-ary vs binary) — identical for F and G since leaves are 32-B digests
    let leaves_f_copy = leaves_f.clone();
    let tt4 = Instant::now();
    let root4 = build_tree_4ary(leaves_f);
    let tree4_s = tt4.elapsed().as_secs_f64();
    let tt2 = Instant::now();
    let root2 = build_tree_2ary(leaves_f_copy);
    let tree2_s = tt2.elapsed().as_secs_f64();

    // 4. Whole-domain folded evaluation + leaf hashing in G (using G::mul_m31 + 160-B leaves)
    let t0 = Instant::now();
    let mut leaves_g = vec![[0u8; 32]; FIBRE_COUNT];
    let mut eval_g_m31_s = 0.0;
    let mut hash_g_s = 0.0;
    let zero_g = [0u8; FOLDED_LEAF_BYTES_G];
    for start in (0..FIBRE_COUNT).step_by(BLOCK) {
        let end = start + BLOCK;
        let part = domain.slice_block(start, end);
        let te = Instant::now();
        let word = part.eval_g_m31(&q1_g, 0);
        eval_g_m31_s += te.elapsed().as_secs_f64();
        let th = Instant::now();
        let mut buf = [0u8; FOLDED_LEAF_BYTES_G];
        for local_u in 0..(BLOCK / 4) {
            let u = (start / 4) + local_u;
            for s in 0..4 {
                buf[40 * s..40 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
            }
            leaves_g[u] = private_leaf_hash_with_digest(HostSha, 0x72, &buf, &salts[u]);
        }
        hash_g_s += th.elapsed().as_secs_f64();
    }
    let thz = Instant::now();
    for u in (1usize << 22)..FIBRE_COUNT {
        leaves_g[u] = private_leaf_hash_with_digest(HostSha, 0x72, &zero_g, &salts[u]);
    }
    let hash_zero_g_s = thz.elapsed().as_secs_f64();
    let total_g_leaves_s = t0.elapsed().as_secs_f64();
    let root_g = build_tree_4ary(leaves_g);

    println!("eval_f_generic_s={eval_f_gen_s:.4}");
    println!("eval_f_m31_s={eval_f_m31_s:.4}");
    println!("hash_active_f_s={hash_f_s:.4} hash_zero_f_s={hash_zero_f_s:.4}");
    println!("total_folded_leaves_f_generic_s={total_f_gen_leaves_s:.4}");
    println!("eval_g_m31_s={eval_g_m31_s:.4}");
    println!("hash_active_g_s={hash_g_s:.4} hash_zero_g_s={hash_zero_g_s:.4}");
    println!("total_folded_leaves_g_m31_s={total_g_leaves_s:.4}");
    println!("tree4_s={tree4_s:.4} tree2_s={tree2_s:.4}");
    println!("delta_eval_m31_s={:.4}", eval_g_m31_s - eval_f_m31_s);
    println!("delta_hash_leaves_s={:.4}", (hash_g_s + hash_zero_g_s) - (hash_f_s + hash_zero_f_s));
    println!("delta_total_m31_s={:.4}", (eval_g_m31_s + hash_g_s + hash_zero_g_s) - (eval_f_m31_s + hash_f_s + hash_zero_f_s));
    println!("delta_total_vs_generic_f_s={:.4}", total_g_leaves_s - total_f_gen_leaves_s);
    println!("roots={:02x}{:02x}/{:02x}{:02x}/{:02x}{:02x}", root4[0], root4[1], root2[0], root2[1], root_g[0], root_g[1]);
}
'''


DIAG_LIB_RS = r'''//! Standalone SBF v3 diagnostic harness for Hybrid G = F[Y]/(Y^2 + 1) vs F5H-A4T/A2T.
//! Dispatches modes 0..=5 x seeds {17, 23, 31} via quint_runner.

use aspis_core::field::decic::{Decic as G, DenseDotGF};
use aspis_core::field::quintic::{
    circle_point_from_param_f, Quintic as F, QuinticCirclePoint, P_U32,
};
use aspis_core::field::M31;
use aspis_core::Digest32;
use aspis_r1_cost_probe::ca_proto::{
    at_table_g, batch_parts_and_horner_f5_ref, batch_parts_and_horner_g_commuted,
    batch_parts_and_horner_g_naive, call_point_weights_f_ref, final_message_at_f5_ref,
    final_message_at_g, final_rounds_f5_ref, final_rounds_g, finish_relation_round_f5_ref,
    finish_relation_round_g, finish_relation_round_gf, hash_folded_leaves_f, hash_folded_leaves_g,
    joint_base_g, line_sums_and_cubic_g, line_sums_and_cubic_g_falpha, point_weights_new_parts,
    powers_g, sample_affine_g, sample_ood_f_simul, scalar_g, scan_words_canonical_slice,
    FOLDED_LEAF_BYTES_G, OPENING_BYTES_G,
};
use aspis_r1_cost_probe::f5w24_format::{
    C1_LEAF_BYTES, C2_LEAF_BYTES, COLS, FOLDED_LEAF_BYTES, OPENING_BYTES, QUERIES,
};
use aspis_r1_cost_probe::f5w24_one_tx::{
    joint_base_f5, line_sums_and_cubic_f5, verify_parents_f5, QueryGeometryF5,
};
use aspis_r1_cost_probe::f5w24_verify::{sample_ood_f_triple, TranscriptF5};
use aspis_r1_cost_probe::f5w24_weights::powers_f;
use aspis_r1_cost_probe::weights::QUARTER;
use core::hint::black_box;
use solana_program::{
    account_info::AccountInfo,
    entrypoint::ProgramResult,
    hash::hashv,
    log::{sol_log_64, sol_log_compute_units},
    program_error::ProgramError,
    pubkey::Pubkey,
};

#[derive(Clone, Copy)]
struct SolanaDigest;
impl Digest32 for SolanaDigest {
    #[inline(always)]
    fn digest(&self, parts: &[&[u8]]) -> [u8; 32] {
        hashv(parts).to_bytes()
    }
    #[inline(always)]
    fn digest_into(&self, parts: &[&[u8]], out: &mut [u8; 32]) {
        #[cfg(target_os = "solana")]
        #[allow(deprecated)]
        unsafe {
            solana_program::syscalls::sol_sha256(
                parts as *const _ as *const u8,
                parts.len() as u64,
                out.as_mut_ptr(),
            );
        }
        #[cfg(not(target_os = "solana"))]
        {
            *out = hashv(parts).to_bytes();
        }
    }
}

#[cfg(target_os = "solana")]
mod arena {
    use core::alloc::{GlobalAlloc, Layout};
    use core::ptr::null_mut;

    const START: usize = solana_program::entrypoint::HEAP_START_ADDRESS as usize;
    const LEN: usize = 32 * 1024;

    pub struct ResetBump;

    #[inline(always)]
    unsafe fn pos_ptr() -> *mut usize {
        START as *mut usize
    }

    impl ResetBump {
        pub unsafe fn save(&self) -> usize {
            let cur = *pos_ptr();
            if cur == 0 { 8 } else { cur }
        }
        pub unsafe fn restore(&self, mark: usize) {
            *pos_ptr() = mark;
        }
    }

    unsafe impl GlobalAlloc for ResetBump {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let p = pos_ptr();
            let mut cur = *p;
            if cur == 0 {
                cur = 8;
            }
            let align = layout.align().max(8);
            let aligned = (cur + align - 1) & !(align - 1);
            let next = aligned + layout.size();
            if next > LEN {
                return null_mut();
            }
            *p = next;
            (START + aligned) as *mut u8
        }
        unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}
    }

    #[global_allocator]
    pub static ALLOCATOR: ResetBump = ResetBump;
}

#[inline(always)]
fn heap_save() -> usize {
    #[cfg(target_os = "solana")]
    unsafe {
        arena::ALLOCATOR.save()
    }
    #[cfg(not(target_os = "solana"))]
    0
}

#[inline(always)]
fn heap_restore(m: usize) {
    #[cfg(target_os = "solana")]
    unsafe {
        arena::ALLOCATOR.restore(m);
    }
    #[cfg(not(target_os = "solana"))]
    let _ = m;
}

#[cfg(not(feature = "no-entrypoint"))]
solana_program::entrypoint!(process_instruction);

struct Rng(u64);
impl Rng {
    fn new(seed: u8) -> Self {
        Self((seed as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0x2026_1214_ca01)
    }
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0
    }
    fn limb(&mut self) -> u32 {
        (self.next() >> 33) as u32 % P_U32
    }
    fn m31(&mut self) -> M31 {
        M31(self.limb())
    }
    fn f(&mut self) -> F {
        F([self.limb(), self.limb(), self.limb(), self.limb(), self.limb()])
    }
    fn g(&mut self) -> G {
        G::new(self.f(), self.f())
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        let mut out = vec![0u8; n];
        for c in out.chunks_exact_mut(4) {
            c.copy_from_slice(&self.limb().to_le_bytes());
        }
        out
    }
}

#[inline(never)]
fn mark(tag: u64, val: u64) {
    sol_log_64(tag, val, 0, 0, 0);
    sol_log_compute_units();
}

/// Mode 0: Primitives (128 dependent iters) + Sequential vs Simultaneous 3-pt OOD.
#[inline(never)]
fn run_mode0(seed: u8) -> ProgramResult {
    let mut rng = Rng::new(seed);
    let mut af = rng.f();
    let bf = black_box(rng.f());
    let mut ag = rng.g();
    let bg = black_box(rng.g());
    let cg = black_box(rng.g());
    let m = black_box(rng.m31());

    mark(100, 0);
    mark(101, 0); // empty bracket

    for _ in 0..128 {
        af = af.mul(bf);
    }
    mark(102, black_box(af).0[0] as u64); // 128 F::mul

    for _ in 0..128 {
        af = af.square();
    }
    mark(103, black_box(af).0[0] as u64); // 128 F::square

    for _ in 0..128 {
        ag = ag.mul(bg);
    }
    mark(104, black_box(ag).lo.0[0] as u64); // 128 G::mul

    for _ in 0..128 {
        ag = ag.mul_add(bg, cg);
    }
    mark(105, black_box(ag).lo.0[0] as u64); // 128 G::mul_add

    for _ in 0..128 {
        ag = ag.square();
    }
    mark(106, black_box(ag).lo.0[0] as u64); // 128 G::square

    for _ in 0..128 {
        ag = ag.mul_f(bf);
    }
    mark(107, black_box(ag).lo.0[0] as u64); // 128 G::mul_f

    for _ in 0..128 {
        ag = ag.mul_f_add(bf, cg);
    }
    mark(108, black_box(ag).lo.0[0] as u64); // 128 G::mul_f_add

    for _ in 0..128 {
        ag = ag.mul_m31(m);
    }
    mark(109, black_box(ag).lo.0[0] as u64); // 128 G::mul_m31

    let gs: Vec<G> = (0..128).map(|_| rng.g()).collect();
    let fs: Vec<F> = (0..128).map(|_| rng.f()).collect();
    mark(110, 0);
    let mut dot = DenseDotGF::new();
    for i in 0..128 {
        dot.push(black_box(gs[i]), black_box(fs[i]));
    }
    let dres = dot.finish();
    mark(111, black_box(dres).lo.0[0] as u64); // 128 DenseDotGF terms

    // Sequential vs Simultaneous 3-pt OOD (including row 30 endpoint absorption!)
    let st = [seed; 32];
    let r27 = rng.bytes(2405);
    let r28 = rng.bytes(605);
    let r29 = rng.bytes(605);
    let y2 = rng.bytes(600);
    let all_ep = rng.bytes(1800);

    mark(120, 0);
    let (pts_seq, st_seq) = sample_ood_f_triple(black_box(st), &r27, &r28, &r29, SolanaDigest)
        .ok_or(ProgramError::InvalidInstructionData)?;
    let mut t_seq = TranscriptF5::new(SolanaDigest, st_seq, aspis_r1_cost_probe::transport::Variant::S2);
    t_seq.absorb(30, &y2);
    mark(121, black_box(pts_seq[0].x.0[0] as u64) ^ (t_seq.state[0] as u64)); // seq OOD + row30 absorb

    let (pts_sim, st_sim) = sample_ood_f_simul(black_box(st), &r27, SolanaDigest)
        .ok_or(ProgramError::InvalidInstructionData)?;
    let mut t_sim = TranscriptF5::new(SolanaDigest, st_sim, aspis_r1_cost_probe::transport::Variant::S2);
    t_sim.absorb(30, &all_ep);
    mark(122, black_box(pts_sim[0].x.0[0] as u64) ^ (t_sim.state[0] as u64)); // simul OOD + row30 absorb
    Ok(())
}

/// Mode 1: Opening transcript + g[0..30] (F vs G-powers vs G-affine) and Claim Batching (F vs G-naive vs G-commuted).
#[inline(never)]
fn run_mode1(seed: u8) -> ProgramResult {
    let mut rng = Rng::new(seed);
    let st = [seed; 32];
    let y2 = rng.bytes(600);
    let inact_f = rng.bytes(20);
    let inact_g = rng.bytes(40);
    let r0_f = rng.bytes(120);
    let r0_g = rng.bytes(240);
    let fr1_f = rng.bytes(152);
    let fr1_g = rng.bytes(272);
    let fm_f = rng.bytes(1280);
    let fm_g = rng.bytes(2560);

    mark(200, 0);
    // 1a. F baseline opening transcript + powers_f::<30>
    {
        let mut t = TranscriptF5::resume(SolanaDigest, black_box(st));
        let gamma = t.scalar_f(30, &y2, true);
        let kappa = t.scalar_f(31, &inact_f, false);
        let a0 = t.scalar_f(32, &r0_f, false);
        let a1 = t.scalar_f(33, &fr1_f, false);
        t.absorb(34, &fm_f);
        let rho = t.scalar_f(35, &[], false);
        let g = powers_f::<COLS>(gamma);
        mark(201, black_box(g[29].0[0] ^ kappa.0[0] ^ a0.0[0] ^ a1.0[0] ^ rho.0[0]) as u64);
    }
    // 1b. G powers opening transcript + powers_g::<30>
    {
        let mut t = TranscriptF5::resume(SolanaDigest, black_box(st));
        let gamma = scalar_g(&mut t, 30, &y2, true, SolanaDigest);
        let kappa = t.scalar_f(31, &inact_g, false);
        let a0 = scalar_g(&mut t, 32, &r0_g, false, SolanaDigest);
        let a1 = scalar_g(&mut t, 33, &fr1_g, false, SolanaDigest);
        t.absorb(34, &fm_g);
        let rho = t.scalar_f(35, &[], false);
        let g = powers_g::<COLS>(gamma);
        mark(202, black_box(g[29].lo.0[0] ^ kappa.0[0] ^ a0.lo.0[0] ^ a1.lo.0[0] ^ rho.0[0]) as u64);
    }
    // 1c. G affine opening transcript + 29 independent c_j (zero powers_g)
    {
        let mut t = TranscriptF5::resume(SolanaDigest, black_box(st));
        let g = sample_affine_g(&mut t, 30, &y2, SolanaDigest);
        let kappa = t.scalar_f(31, &inact_g, false);
        let a0 = scalar_g(&mut t, 32, &r0_g, false, SolanaDigest);
        let a1 = scalar_g(&mut t, 33, &fr1_g, false, SolanaDigest);
        t.absorb(34, &fm_g);
        let rho = t.scalar_f(35, &[], false);
        mark(203, black_box(g[29].lo.0[0] ^ kappa.0[0] ^ a0.lo.0[0] ^ a1.lo.0[0] ^ rho.0[0]) as u64);
    }

    // Claim batching: F baseline vs G naive vs G commuted
    let g_f = powers_f::<COLS>(rng.f());
    let g_g = powers_g::<COLS>(rng.g());
    let values: Vec<F> = (0..4 * COLS).map(|_| rng.f()).collect();
    let ep0: Vec<F> = (0..COLS).map(|_| rng.f()).collect();
    let ep1: Vec<F> = (0..COLS).map(|_| rng.f()).collect();
    let in_f = rng.f();
    let in_g = rng.g();
    let kappa = rng.f();

    mark(210, 0);
    let cf = batch_parts_and_horner_f5_ref(&g_f, &values, &ep0, &ep1, &y2, in_f, kappa);
    mark(211, black_box(cf).0[0] as u64); // F baseline
    let cgn = batch_parts_and_horner_g_naive(&g_g, &values, &ep0, &ep1, &y2, in_g, kappa);
    mark(212, black_box(cgn).lo.0[0] as u64); // G naive
    let cgc = batch_parts_and_horner_g_commuted(&g_g, &values, &ep0, &ep1, &y2, in_g, kappa);
    mark(213, black_box(cgc).lo.0[0] as u64); // G commuted
    Ok(())
}

/// Mode 2: First-fold joint_base (F vs G) and Second-fold line_sums_and_cubic (F vs G vs Alt-4a).
#[inline(never)]
fn run_mode2(seed: u8) -> ProgramResult {
    let mut rng = Rng::new(seed);
    let g_f = powers_f::<COLS>(rng.f());
    let g_g = powers_g::<COLS>(rng.g());
    let openings_g = rng.bytes(QUERIES * OPENING_BYTES_G);
    let openings_f = &openings_g[..QUERIES * OPENING_BYTES];
    let circle: Vec<[F; 4]> = (0..QUERIES).map(|_| [rng.f(), rng.f(), rng.f(), rng.f()]).collect();
    let queries: [u32; QUERIES] = core::array::from_fn(|i| ((i as u32) * 987_653 + seed as u32) & 0x00ff_ffff);
    let inverses: Vec<[M31; 5]> = (0..QUERIES).map(|_| core::array::from_fn(|_| rng.m31())).collect();
    let line_z: Vec<M31> = (0..QUERIES).map(|_| rng.m31()).collect();
    let geo = QueryGeometryF5 { inverses: inverses.clone(), line_z };
    let w: [F; QUERIES] = core::array::from_fn(|_| rng.f());
    let line: Vec<[F; 2]> = (0..QUERIES)
        .map(|i| {
            let r = w[i].mul_m31(QUARTER);
            [r, r.mul_m31(inverses[i][4])]
        })
        .collect();
    let alpha_f = [rng.f(), rng.f()];
    let alpha_g = [rng.g(), rng.g()];

    let h = heap_save();
    mark(300, 0);
    let merged_f = joint_base_f5(openings_f, &g_f, &circle).map_err(|_| ProgramError::InvalidInstructionData)?;
    mark(301, black_box(merged_f[0].0[0]) as u64); // joint_base_f5 (verbatim)
    heap_restore(h);

    let merged_g = joint_base_g(&openings_g, &g_g, &circle).map_err(|_| ProgramError::InvalidInstructionData)?;
    mark(302, black_box(merged_g[0].lo.0[0]) as u64); // joint_base_g
    heap_restore(h);

    let (l1f, r1f, r2f) = line_sums_and_cubic_f5(openings_f, &queries, &geo, &w, &line, alpha_f, merged_f);
    mark(303, black_box(l1f.0[0] ^ r1f.0[0] ^ r2f.0[0]) as u64); // line_sums_and_cubic_f5 (verbatim)

    let (l1g, r1g, r2g) = line_sums_and_cubic_g(&openings_g, &queries, &geo, &w, &line, alpha_g, merged_g);
    mark(304, black_box(l1g.lo.0[0] ^ r1g.lo.0[0] ^ r2g.lo.0[0]) as u64); // line_sums_and_cubic_g

    let (l1a, r1a, r2a) = line_sums_and_cubic_g_falpha(&openings_g, &queries, &geo, &w, &line, alpha_f, merged_g);
    mark(305, black_box(l1a.lo.0[0] ^ r1a.lo.0[0] ^ r2a.lo.0[0]) as u64); // Alt-4a (G leaves, F alpha)
    Ok(())
}

/// Mode 3: Relation rounds, final_rounds, final_message_at, PointWeights::at_table, final mul check.
#[inline(never)]
fn run_mode3(seed: u8) -> ProgramResult {
    let mut rng = Rng::new(seed);
    let buf = rng.bytes(2560);
    let alpha_f = [rng.f(), rng.f()];
    let alpha_g = [rng.g(), rng.g()];
    let claim_f = rng.f();
    let claim_g = rng.g();
    let st = [seed; 32];

    let alpha_pt = Box::new(core::array::from_fn::<F, 10, _>(|_| rng.f()));
    let mut z = Box::new([QuinticCirclePoint { x: F::ZERO, y: F::ZERO }; 3]);
    for k in 0..3 {
        loop {
            let t = rng.f();
            if let Some(pt) = circle_point_from_param_f(t) {
                z[k] = pt;
                break;
            }
        }
    }
    let kappa = rng.f();
    let r: [F; 6] = core::array::from_fn(|_| rng.f());
    let digits = Box::new(core::array::from_fn::<[F; 4], 3, _>(|d| {
        let (a, b) = (r[2 * d], r[2 * d + 1]);
        let ab = a.mul(b);
        [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
    }));
    let mut eq_vec = vec![F::ZERO; 64];
    eq_vec[..4].copy_from_slice(&digits[0]);
    let mut n = 4;
    for b in 2..6 {
        for j in 0..n {
            let high = eq_vec[j].mul(r[b]);
            eq_vec[j + n] = high;
            eq_vec[j] = eq_vec[j].sub(high);
        }
        n *= 2;
    }
    let eq: &[F; 64] = eq_vec.as_slice().try_into().unwrap();
    let lambda = rng.f();
    let q_at = rng.f();
    let rhs2_f = rng.f();
    let rhs2_g = rng.g();

    mark(400, 0);
    let c0f = finish_relation_round_f5_ref(&buf[..120], alpha_f[0], claim_f);
    let c1f = finish_relation_round_f5_ref(&buf[120..240], alpha_f[1], c0f);
    mark(401, black_box(c1f).0[0] as u64); // 2 relation rounds F

    let c0g = finish_relation_round_g(&buf[..240], alpha_g[0], claim_g);
    let c1g = finish_relation_round_g(&buf[240..480], alpha_g[1], c0g);
    mark(402, black_box(c1g).lo.0[0] as u64); // 2 relation rounds G

    let c0a = finish_relation_round_gf(&buf[..240], alpha_f[0], claim_g);
    let c1a = finish_relation_round_gf(&buf[240..480], alpha_f[1], c0a);
    mark(403, black_box(c1a).lo.0[0] as u64); // 2 relation rounds Alt-4a (G coeffs, F alpha)

    let mut tf = TranscriptF5::resume(SolanaDigest, black_box(st));
    let _lam_f = tf.scalar_f(49, &[0u8; 40], false);
    let (cur_f, _rf) = final_rounds_f5_ref(&mut tf, &buf[..240], c1f.add(rhs2_f.mul(lambda)))
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    mark(404, black_box(cur_f).0[0] as u64); // row49 + 6 final_rounds F

    let mut tg = TranscriptF5::resume(SolanaDigest, black_box(st));
    let _lam_g = tg.scalar_f(49, &[0u8; 80], false);
    let (cur_g, _rg) = final_rounds_g(&mut tg, &buf[..480], c1g.add(rhs2_g.mul_f(lambda)))
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    mark(405, black_box(cur_g).lo.0[0] as u64); // row49 + 6 final_rounds G

    let f_at_f = final_message_at_f5_ref(&buf[..1280], eq);
    mark(406, black_box(f_at_f).0[0] as u64); // final_message_at F

    let f_at_g = final_message_at_g(&buf[..2560], eq);
    mark(407, black_box(f_at_g).lo.0[0] as u64); // final_message_at G

    let h = heap_save();
    let w_at_f = call_point_weights_f_ref(*alpha_pt, &z, alpha_f, kappa, r, eq, &digits)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let chk_f = f_at_f.mul(w_at_f.add(q_at.mul(lambda)));
    mark(408, black_box(chk_f).0[0] as u64); // PointWeights::new + at_table + final check F
    heap_restore(h);

    let (wf2, pts2) = point_weights_new_parts(*alpha_pt, &z).map_err(|_| ProgramError::InvalidInstructionData)?;
    let w_at_g = at_table_g(&wf2, &pts2, alpha_g, kappa, r, eq, &digits);
    let chk_g = f_at_g.mul(w_at_g.add_f(q_at.mul(lambda)));
    mark(409, black_box(chk_g).lo.0[0] as u64); // PointWeights::new + at_table_g + final check G
    Ok(())
}

/// Mode 4: Folded leaf hashing (F 114 B vs G 194 B) + Canonical word scan (+2,900 B).
#[inline(never)]
fn run_mode4(seed: u8) -> ProgramResult {
    let mut rng = Rng::new(seed);
    let salts: [[u8; 32]; QUERIES] = core::array::from_fn(|i| [(seed.wrapping_add(i as u8)); 32]);
    // Single 17,824-B canonical buffer shared across scan_f (14,924 B), scan_g (17,824 B),
    // leaves_f (1,360 B), leaves_g (2,720 B), and 4-ary parent nodes (14,656 B).
    let scan_g = rng.bytes(17_824);
    let scan_f = &scan_g[..14_924];
    let leaves_f = &scan_g[..QUERIES * FOLDED_LEAF_BYTES];
    let leaves_g = &scan_g[..QUERIES * FOLDED_LEAF_BYTES_G];

    mark(500, 0);
    let hf = hash_folded_leaves_f(SolanaDigest, leaves_f, &salts);
    mark(501, black_box(hf[0]) as u64); // 17 folded leaves F (114 B)

    let hg = hash_folded_leaves_g(SolanaDigest, leaves_g, &salts);
    mark(502, black_box(hg[0]) as u64); // 17 folded leaves G (194 B)

    let ok_f = scan_words_canonical_slice(scan_f);
    mark(503, black_box(ok_f) as u64); // canonical scan F (14,924 B)

    let ok_g = scan_words_canonical_slice(&scan_g);
    mark(504, black_box(ok_g) as u64); // canonical scan G (17,824 B)

    // Sanity check: verify_parents_f5 (4-ary, exact same 32-B digests for F and G -> 0 delta)
    let mut ix: [u32; QUERIES] = core::array::from_fn(|i| (i as u32) * 524_288);
    let mut val = [[0u8; 32]; QUERIES];
    let nodes = &scan_g[..458 * 32];
    let dummy_root = [0u8; 32];
    mark(505, 0);
    let _ = verify_parents_f5(SolanaDigest, &dummy_root, &mut ix, &mut val, QUERIES, nodes);
    mark(506, black_box(val[0][0]) as u64);
    Ok(())
}

struct Mode5Inputs {
    st: [u8; 32],
    buf: Vec<u8>, // single 17,824-B canonical buffer sliced for openings, scan, leaves, transcripts
    salts: Box<[[u8; 32]; QUERIES]>,
    values: Vec<F>,
    circle: Vec<[F; 4]>,
    queries: [u32; QUERIES],
    geo: QueryGeometryF5,
    w: [F; QUERIES],
    line: Vec<[F; 2]>,
    alpha_pt: [F; 10],
    r: [F; 6],
    digits: [[F; 4]; 3],
    eq: Vec<F>,
    q_at: F,
}

#[inline(never)]
fn mode5_run_f(inp: &Mode5Inputs) -> Result<u64, ProgramError> {
    let b = inp.buf.as_slice();
    let eq: &[F; 64] = inp.eq.as_slice().try_into().unwrap();
    let _ok = scan_words_canonical_slice(&b[..14_924]);
    let (z, st3) = sample_ood_f_triple(black_box(inp.st), &b[..2405], &b[..605], &b[605..1210], SolanaDigest)
        .ok_or(ProgramError::InvalidInstructionData)?;
    let mut t = TranscriptF5::new(SolanaDigest, st3, aspis_r1_cost_probe::transport::Variant::S2);
    let gamma = t.scalar_f(30, &b[..600], true);
    let kappa = t.scalar_f(31, &b[..20], false);
    let a0 = t.scalar_f(32, &b[..120], false);
    let a1 = t.scalar_f(33, &b[..152], false);
    t.absorb(34, &b[..1280]);
    let _rho = t.scalar_f(35, &[], false);
    let g = Box::new(powers_f::<COLS>(gamma));
    let claim = batch_parts_and_horner_f5_ref(&g, &inp.values, &inp.values[..COLS], &inp.values[COLS..2 * COLS], &b[..600], F::ZERO, kappa);
    let h_jb = heap_save();
    let merged = joint_base_f5(&b[..QUERIES * OPENING_BYTES], &g, &inp.circle).map_err(|_| ProgramError::InvalidInstructionData)?;
    heap_restore(h_jb);
    let (_l1, _r1, r2) = line_sums_and_cubic_f5(&b[..QUERIES * OPENING_BYTES], &inp.queries, &inp.geo, &inp.w, &inp.line, [a0, a1], merged);
    let c0 = finish_relation_round_f5_ref(&b[..120], a0, claim);
    let c1 = finish_relation_round_f5_ref(&b[32..152], a1, c0);
    let lam = t.scalar_f(49, &[0u8; 40], false);
    let (cur, _rf) = final_rounds_f5_ref(&mut t, &b[..240], c1.add(r2.mul(lam)))
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let f_at = final_message_at_f5_ref(&b[..1280], eq);
    let w_at = call_point_weights_f_ref(inp.alpha_pt, &z, [a0, a1], kappa, inp.r, eq, &inp.digits)
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let chk = f_at.mul(w_at.add(inp.q_at.mul(lam)));
    let hf = hash_folded_leaves_f(SolanaDigest, &b[..QUERIES * FOLDED_LEAF_BYTES], &inp.salts);
    Ok(black_box(chk.0[0] ^ cur.0[0] ^ (hf[0] as u32)) as u64)
}

#[inline(never)]
fn mode5_run_g(inp: &Mode5Inputs, affine: bool) -> Result<u64, ProgramError> {
    let b = inp.buf.as_slice();
    let eq: &[F; 64] = inp.eq.as_slice().try_into().unwrap();
    let _ok = scan_words_canonical_slice(&b[..14_924]) & scan_words_canonical_slice(&b[..2_900]);
    let (z, st3) = sample_ood_f_simul(black_box(inp.st), &b[..2405], SolanaDigest)
        .ok_or(ProgramError::InvalidInstructionData)?;
    let mut t = TranscriptF5::new(SolanaDigest, st3, aspis_r1_cost_probe::transport::Variant::S2);
    let g: Box<[G; COLS]> = if affine {
        Box::new(sample_affine_g(&mut t, 30, &b[..1800], SolanaDigest))
    } else {
        let gamma = scalar_g(&mut t, 30, &b[..1800], true, SolanaDigest);
        Box::new(powers_g::<COLS>(gamma))
    };
    let kappa = t.scalar_f(31, &b[..40], false);
    let a0 = scalar_g(&mut t, 32, &b[..240], false, SolanaDigest);
    let a1 = scalar_g(&mut t, 33, &b[..272], false, SolanaDigest);
    t.absorb(34, &b[..2560]);
    let _rho = t.scalar_f(35, &[], false);
    let claim = batch_parts_and_horner_g_commuted(&g, &inp.values, &inp.values[..COLS], &inp.values[COLS..2 * COLS], &b[..600], G::ZERO, kappa);
    let h_jb = heap_save();
    let merged = joint_base_g(&b[..QUERIES * OPENING_BYTES_G], &g, &inp.circle).map_err(|_| ProgramError::InvalidInstructionData)?;
    heap_restore(h_jb);
    let (_l1, _r1, r2) = line_sums_and_cubic_g(&b[..QUERIES * OPENING_BYTES_G], &inp.queries, &inp.geo, &inp.w, &inp.line, [a0, a1], merged);
    let c0 = finish_relation_round_g(&b[..240], a0, claim);
    let c1 = finish_relation_round_g(&b[32..272], a1, c0);
    let lam = t.scalar_f(49, &[0u8; 80], false);
    let (cur, _rg) = final_rounds_g(&mut t, &b[..480], c1.add(r2.mul_f(lam)))
        .map_err(|_| ProgramError::InvalidInstructionData)?;
    let f_at = final_message_at_g(&b[..2560], eq);
    let (wf, pts) = point_weights_new_parts(inp.alpha_pt, &z).map_err(|_| ProgramError::InvalidInstructionData)?;
    let w_at = at_table_g(&wf, &pts, [a0, a1], kappa, inp.r, eq, &inp.digits);
    let chk = f_at.mul(w_at.add_f(inp.q_at.mul(lam)));
    let hg = hash_folded_leaves_g(SolanaDigest, &b[..QUERIES * FOLDED_LEAF_BYTES_G], &inp.salts);
    Ok(black_box(chk.lo.0[0] ^ cur.lo.0[0] ^ (hg[0] as u32)) as u64)
}

/// Mode 5: Integrated back-to-back delta check of ALL affected sections combined:
/// (F baseline) vs (Hybrid G powers + simul OOD) vs (Hybrid G affine + simul OOD).
#[inline(never)]
fn run_mode5(seed: u8) -> ProgramResult {
    let mut rng = Rng::new(seed);
    let inverses: Vec<[M31; 5]> = (0..QUERIES).map(|_| core::array::from_fn(|_| rng.m31())).collect();
    let line_z: Vec<M31> = (0..QUERIES).map(|_| rng.m31()).collect();
    let w: [F; QUERIES] = core::array::from_fn(|_| rng.f());
    let line: Vec<[F; 2]> = (0..QUERIES)
        .map(|i| {
            let r = w[i].mul_m31(QUARTER);
            [r, r.mul_m31(inverses[i][4])]
        })
        .collect();
    let r: [F; 6] = core::array::from_fn(|_| rng.f());
    let digits: [[F; 4]; 3] = core::array::from_fn(|d| {
        let (a, b) = (r[2 * d], r[2 * d + 1]);
        let ab = a.mul(b);
        [F::ONE.sub(a).sub(b).add(ab), a.sub(ab), b.sub(ab), ab]
    });
    let mut eq = vec![F::ZERO; 64];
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
    let inp = Box::new(Mode5Inputs {
        st: [seed; 32],
        buf: rng.bytes(QUERIES * OPENING_BYTES_G),
        salts: Box::new(core::array::from_fn(|i| [(seed.wrapping_add(i as u8)); 32])),
        values: (0..4 * COLS).map(|_| rng.f()).collect(),
        circle: (0..QUERIES).map(|_| [rng.f(), rng.f(), rng.f(), rng.f()]).collect(),
        queries: core::array::from_fn(|i| ((i as u32) * 987_653 + seed as u32) & 0x00ff_ffff),
        geo: QueryGeometryF5 { inverses, line_z },
        w,
        line,
        alpha_pt: core::array::from_fn(|_| rng.f()),
        r,
        digits,
        eq,
        q_at: rng.f(),
    });
    let h = heap_save();
    mark(600, 0);
    let f_out = mode5_run_f(&inp)?;
    mark(601, f_out);
    heap_restore(h);
    let gp_out = mode5_run_g(&inp, false)?;
    mark(602, gp_out);
    heap_restore(h);
    let ga_out = mode5_run_g(&inp, true)?;
    mark(603, ga_out);
    Ok(())
}

pub fn process_instruction(
    _program_id: &Pubkey,
    _accounts: &[AccountInfo],
    data: &[u8],
) -> ProgramResult {
    if data.len() < 2 {
        return Err(ProgramError::InvalidInstructionData);
    }
    match data[0] {
        0 => run_mode0(data[1]),
        1 => run_mode1(data[1]),
        2 => run_mode2(data[1]),
        3 => run_mode3(data[1]),
        4 => run_mode4(data[1]),
        5 => run_mode5(data[1]),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}
'''


def write_if_changed(path: Path, content: str) -> None:
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


def main() -> None:
    root = Path(sys.argv[1])
    # 1. Install decic.rs in aspis-core
    decic_path = root / "crates/aspis-core/src/field/decic.rs"
    write_if_changed(decic_path, DECIC_RS)
    field_rs = root / "crates/aspis-core/src/field.rs"
    ftxt = field_rs.read_text()
    if "pub mod decic;" not in ftxt:
        target = "pub mod quintic;\npub use quintic::Quintic;"
        assert target in ftxt, "quintic export not found in field.rs"
        ftxt = ftxt.replace(
            target,
            target + "\npub mod decic;\npub use decic::Decic;",
            1,
        )
        field_rs.write_text(ftxt)

    # 2. Install ca_proto.rs in aspis-r1-cost-probe
    proto_path = root / "crates/aspis-r1-cost-probe/src/ca_proto.rs"
    write_if_changed(proto_path, CA_PROTO_RS)
    lib_rs = root / "crates/aspis-r1-cost-probe/src/lib.rs"
    ltxt = lib_rs.read_text()
    if "pub mod ca_proto;" not in ltxt:
        ltxt = ltxt.rstrip() + "\npub mod ca_proto;\n"
        lib_rs.write_text(ltxt)

    # 3. Install native differential test and prover benchmark examples
    write_if_changed(root / "crates/aspis-r1-cost-probe/examples/ca_diff.rs", CA_DIFF_RS)
    write_if_changed(root / "crates/aspis-r1-cost-probe/examples/ca_prover_bench.rs", CA_PROVER_BENCH_RS)

    # 4. Install SBF v3 diagnostic entrypoint
    write_if_changed(root / "programs/r1-cost-probe/src/lib.rs", DIAG_LIB_RS)
    print(f"Installed Hybrid G CA benchmark overlay into {root}")


if __name__ == "__main__":
    main()
