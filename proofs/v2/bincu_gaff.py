#!/usr/bin/env python3
r"""Reproducible overlay: Binary (F5H-A2T) + Hybrid G = F[Y]/(Y^2 + 1) + G-aff + simultaneous 3-point OOD.

Applies on top of the F5H-A2T Stage-5 RAM workspace (`prepare_ram.sh <dir> a2t 5`).
Upgrades opening batching (`g[0..30]` independent affine coefficients in G), opening folds
(`alpha0`, `alpha1` in G), simultaneous 3-point OOD draws from one absorbed r27 state,
the Stage-5 low-RAM prover, and the joint (H1, H2, D) F-linear rank guard (520 x 3,072).

Fixed protocol invariants preserved:
  - Binary SHA-256 trees (arity 2, 24 levels, SLOT_NODES = [338, 338, 306], 32-B digests, 32-B salts)
  - 17 distinct queries on 2^24 fibres (2^26 points)
  - COLS = 30 (27 base M31 + H1 + H2 + D), width-24 Plonky3 Poseidon2, dual copy checks in F
  - Trimmed semantic (27 coeffs) and fold (6 coeffs) sumchecks, 3 OOD points in F \ M
  - All hardened adapter and pool settlement checks unchanged
  - Proof size: 60,972 bytes (57,842 - 10 + 3,140)

Usage: python3 bincu_gaff.py [workspace_root]
"""
from pathlib import Path
import sys


DECIC_RS = r'''//! Quadratic extension G = F[Y] / (Y^2 + 1) over F = M31[X] / (X^5 - X - 6).
//!
//! Because p = 2^31 - 1 == 3 (mod 4) and [F : M31] = 5 is odd, (p^5 - 1)/2 is odd,
//! so (-1)^((p^5 - 1)/2) = -1 in F and Y^2 + 1 is irreducible over F.
//! Thus |G| = p^10 ~ 2^310.000000 and Karatsuba multiplication uses 3 F::mul_raw with
//! zero constant multiplications for Y^2 = -1.
#![allow(clippy::should_implement_trait)]

use super::quintic::{gamma_sample_f, inv_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64};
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

    /// Mixed G x F multiplication: (lo + hi*Y) * f = (lo*f) + (hi*f)*Y (2 F::mul).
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
    ///   p0[k] + 64*P - p1[k]          in (14*P, 114*P) < P * 2^31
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

    /// Exact multiplicative inverse in G = F[Y]/(Y^2 + 1): (a + bY)^-1 = (a - bY) / (a^2 + b^2).
    #[inline(never)]
    pub fn try_inv(self) -> Option<Self> {
        let norm = self.lo.square().add(self.hi.square());
        let inv_norm = inv_f(norm)?;
        Some(Self {
            lo: self.lo.mul(inv_norm),
            hi: self.hi.neg().mul(inv_norm),
        })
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


F5W24_FORMAT_RS = r'''//! Wire format and canonicality scan for Binary (F5H-A2T) + Hybrid G-aff + simultaneous OOD.

use crate::transport::Variant;
use crate::verifier::Error;

pub const COLS: usize = 30;
pub const BASE_COLS: usize = 27;
pub const EXT_COLS: usize = 3;
pub const OOD_POINTS: usize = 3;
pub const F_BYTES: usize = 20;
pub const G_BYTES: usize = 40;
pub const QUERIES: usize = 17;

pub const TREE_ARITY: usize = 2;
pub const TREE_LEVELS: usize = 24;
pub const MAGIC: &[u8; 8] = b"ASPIS5BG";
pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5h-a2t-gaff";
pub const SEM_ROUND_COEFFS: usize = 27;
pub const FOLD_ROUND_COEFFS: usize = 6;

// Semantic section (rows 0..=27): c1_root (32) + 28 headers (140) + c2_root (32) + mask_sum (20)
// + 10 trimmed rounds (10 * 540 = 5,400) + row 27 claims (4 * 30 * 20 = 2,400) = 8,024 B.
// Simultaneous 3-point OOD endpoints (endpoint0 || endpoint1 || y2 = 3 * 30 * 20 = 1,800 B)
// follow immediately as raw canonical F elements at OFF_OOD..OFF_INACTIVE.
pub const SEMANTIC_PREFIX_BYTES: usize =
    32 + 28 * 5 + 32 + 20 + 10 * (SEM_ROUND_COEFFS * F_BYTES) + (4 * COLS * F_BYTES);
pub const SEMANTIC_BYTES: usize = SEMANTIC_PREFIX_BYTES;

pub const HEADER_BYTES: usize = 16;
pub const OOD_ENDPOINTS_BYTES: usize = OOD_POINTS * COLS * F_BYTES; // 1,800 (ep0 || ep1 || y2)
pub const INACTIVE_BYTES: usize = G_BYTES; // 40
pub const ROUND_BYTES: usize = FOLD_ROUND_COEFFS * G_BYTES; // 240
pub const FOLDED_ROOT_BYTES: usize = 32;
pub const FINAL_BYTES: usize = 64 * G_BYTES; // 2,560

pub const C1_POINT_BYTES: usize = BASE_COLS * 4 + F_BYTES; // 128
pub const C1_LEAF_BYTES: usize = 4 * C1_POINT_BYTES; // 512
pub const C2_POINT_BYTES: usize = 2 * F_BYTES; // 40 (H1, H2)
pub const C2_LEAF_BYTES: usize = 4 * C2_POINT_BYTES; // 160
pub const FOLDED_LEAF_BYTES: usize = 4 * G_BYTES; // 160
pub const OPENING_BYTES: usize =
    C1_LEAF_BYTES + C2_LEAF_BYTES + 32 + 32 + FOLDED_LEAF_BYTES + 32; // 928
pub const OPENINGS_BYTES: usize = QUERIES * OPENING_BYTES; // 15,776

pub const SLOT_NODES: [usize; 3] = [338, 338, 306];
pub const NODES_BYTES: usize = (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]) * 32; // 31,424
pub const CERTIFICATE_BYTES: usize = 6 * 2 * G_BYTES; // 480
pub const GEOMETRY_BYTES: usize = QUERIES * 20; // 340

pub const OFF_HEADER: usize = 0;
pub const OFF_SEMANTIC: usize = OFF_HEADER + HEADER_BYTES; // 16
pub const OFF_OOD: usize = OFF_SEMANTIC + SEMANTIC_BYTES; // 8,040
pub const OFF_INACTIVE: usize = OFF_OOD + OOD_ENDPOINTS_BYTES; // 9,840
pub const OFF_ROUND0: usize = OFF_INACTIVE + INACTIVE_BYTES; // 9,880
pub const OFF_FOLDED_ROOT: usize = OFF_ROUND0 + ROUND_BYTES; // 10,120
pub const OFF_ROUND1: usize = OFF_FOLDED_ROOT + FOLDED_ROOT_BYTES; // 10,152
pub const OFF_FINAL: usize = OFF_ROUND1 + ROUND_BYTES; // 10,392
pub const OFF_OPENINGS: usize = OFF_FINAL + FINAL_BYTES; // 12,952
pub const OFF_NODES: usize = OFF_OPENINGS + OPENINGS_BYTES; // 28,728
pub const OFF_CERTIFICATE: usize = OFF_NODES + NODES_BYTES; // 60,152
pub const OFF_GEOMETRY: usize = OFF_CERTIFICATE + CERTIFICATE_BYTES; // 60,632
pub const PROOF_BYTES: usize = OFF_GEOMETRY + GEOMETRY_BYTES; // 60,972

const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_024);
const _: () = assert!(SEMANTIC_BYTES == 8_024);
const _: () = assert!(OPENING_BYTES == 928);
const _: () = assert!(PROOF_BYTES == 60_972);

pub const fn slot_offset(slot: usize) -> usize {
    let mut at = OFF_NODES;
    let mut i = 0;
    while i < slot {
        at += 32 * SLOT_NODES[i];
        i += 1;
    }
    at
}

pub const fn row_shape_f5(row: u8) -> Option<(u8, usize)> {
    match row {
        0..=3 | 5..=15 => Some((0, 0)),
        4 => Some((1, 32)),
        16 => Some((2, F_BYTES)),
        17..=26 => Some((2, SEM_ROUND_COEFFS * F_BYTES)),
        27 => Some((3, 4 * COLS * F_BYTES)),
        _ => None,
    }
}

#[inline(always)]
pub fn parse_record_f5(row: u8, record: &[u8]) -> Result<&[u8], Error> {
    let Some((tag, size)) = row_shape_f5(row) else {
        return Err(Error::Semantic);
    };
    if record.len() != 5 + size
        || record[0] != tag
        || record[1..5] != (size as u32).to_le_bytes()
    {
        return Err(Error::Semantic);
    }
    Ok(&record[5..])
}

#[cfg(feature = "prover")]
pub fn encode_record_f5(row: u8, payload: &[u8]) -> Result<alloc::vec::Vec<u8>, Error> {
    let Some((tag, size)) = row_shape_f5(row) else {
        return Err(Error::Semantic);
    };
    if payload.len() != size {
        return Err(Error::Semantic);
    }
    let mut out = alloc::vec::Vec::with_capacity(5 + size);
    out.push(tag);
    out.extend_from_slice(&(size as u32).to_le_bytes());
    out.extend_from_slice(payload);
    Ok(out)
}

#[inline(never)]
pub fn parse_shape_f5(proof: &[u8]) -> Result<(), Error> {
    if proof.len() != PROOF_BYTES
        || &proof[..8] != MAGIC
        || proof[8] != Variant::S2.tag()
        || proof[9..16] != [0u8; 7]
    {
        return Err(Error::Parse);
    }
    Ok(())
}

#[inline(always)]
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
}

/// Canonical M31 word scan over OOD endpoints (ep0||ep1||y2), inactive, round0, round1,
/// final_message, and all 17 query leaves (C1, C2, and G-valued folded leaves).
/// (Semantic rows 16..=27, certificate, and geometry hints are canonically checked during decode.)
#[inline(never)]
pub fn canonical_scan_f5(proof: &[u8]) -> Result<(), Error> {
    if !scan_words_canonical(&proof[OFF_OOD..OFF_FOLDED_ROOT])
        || !scan_words_canonical(&proof[OFF_ROUND1..OFF_OPENINGS])
    {
        return Err(Error::Parse);
    }
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        if !scan_words_canonical(&q[..C1_LEAF_BYTES + C2_LEAF_BYTES])
            || !scan_words_canonical(
                &q[C1_LEAF_BYTES + C2_LEAF_BYTES + 64
                    ..C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES],
            )
        {
            return Err(Error::Parse);
        }
    }
    Ok(())
}
'''


F5W24_WEIGHTS_RS = r'''//! Final opening weights in native quintic F and hybrid decic G = F[Y]/(Y^2 + 1).
//!
//! Uses `crate::transport::TAU` (`[3, 4, 2, 0, 1]`), `crate::weights::{QUARTER, PERM}`,
//! heap-allocated F-valued OOD circle factors, and single-column F masking.
//! `at_table_g` accumulates the pure-F bilinear 4x4 matrix M[u][v] weighted by kappa^k
//! and contracts once against (alpha0^k, alpha1^k) in G.

use alloc::vec::Vec;
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{double_x_f, Quintic as F, QuinticCirclePoint};
use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};
use crate::transport::{Variant, TAU};
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub const S2_INACTIVE_GROUPS: [u8; 64] = [0, 1, 2, 3, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 4, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7, 4, 7, 7, 7, 7, 4, 5, 5, 5, 4, 5, 5, 5, 8, 9, 10, 11, 12, 2, 2, 13, 4, 5, 5, 6, 4, 5, 5, 6, 7, 7, 7, 7];
pub const S2_INACTIVE_MASKS: [u16; 14] = [33025, 49345, 49280, 16449, 32767, 16383, 49151, 65535, 49408, 57472, 49216, 49153, 33024, 49217];

#[inline(always)]
pub fn powers_f<const N: usize>(x: F) -> [F; N] {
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
pub fn field_f(bytes: &[u8], i: usize) -> F {
    let b = &bytes[20 * i..20 * i + 20];
    F([
        u32::from_le_bytes([b[0], b[1], b[2], b[3]]),
        u32::from_le_bytes([b[4], b[5], b[6], b[7]]),
        u32::from_le_bytes([b[8], b[9], b[10], b[11]]),
        u32::from_le_bytes([b[12], b[13], b[14], b[15]]),
        u32::from_le_bytes([b[16], b[17], b[18], b[19]]),
    ])
}

#[inline(always)]
pub fn field_g(bytes: &[u8], i: usize) -> G {
    let b = &bytes[40 * i..40 * i + 40];
    G {
        lo: field_f(&b[..20], 0),
        hi: field_f(&b[20..40], 0),
    }
}

#[inline(always)]
pub fn kappa_sum_f(kappa: F, parts: &[F; 8]) -> F {
    let mut sum = parts[7];
    let mut kind = 7;
    while kind > 0 {
        kind -= 1;
        sum = sum.mul_add(kappa, parts[kind]);
    }
    sum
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

fn inactive_groups_f(eq: &[F; 64]) -> [F; 14] {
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
    let groups = inactive_groups_f(eq);
    let g4567 = groups[4].add(groups[5]).add(groups[6]).add(groups[7]);
    let s00 = groups[0].add(groups[1]).add(groups[3]).add(g4567).add(groups[11]).add(groups[13]);
    let s12 = groups[1].add(groups[3]).add(g4567).add(groups[10]).add(groups[13]);
    let s13 = groups[1].add(groups[2]).add(g4567).add(groups[9]);
    let s20 = groups[0].add(g4567).add(groups[8]).add(groups[12]);
    let s31 = g4567.add(groups[9]);
    let s32 = groups[1]
        .add(groups[2])
        .add(groups[3])
        .add(groups[4])
        .add(groups[7])
        .add(groups[8])
        .add(groups[9])
        .add(groups[10])
        .add(groups[11])
        .add(groups[13]);
    let s33 = groups[0]
        .add(groups[1])
        .add(groups[2])
        .add(groups[6])
        .add(groups[7])
        .add(groups[8])
        .add(groups[9])
        .add(groups[10])
        .add(groups[11])
        .add(groups[12])
        .add(groups[13]);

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

pub struct PointWeightsF5W24 {
    wide_factors: Vec<F>,
    points: [[F; 10]; 3],
}

impl PointWeightsF5W24 {
    #[inline(never)]
    pub fn new(alpha: [F; 10], z: &[QuinticCirclePoint; 3]) -> Result<Self, Error> {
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
        Ok(Self {
            wide_factors,
            points: [alpha, successor_point_f(&alpha), xor12_point_f(&alpha)],
        })
    }

    pub fn raw(&self, kind: usize, j: usize) -> F {
        match kind {
            0 => {
                let g = S2_INACTIVE_GROUPS[j >> 4] as usize;
                if (S2_INACTIVE_MASKS[g] >> (j & 15)) & 1 != 0 {
                    F::ONE
                } else {
                    F::ZERO
                }
            }
            1..=3 => {
                let row = Variant::S2.row(j);
                let pt = &self.points[kind - 1];
                let mut prod = F::ONE;
                let mut i = 0;
                while i < 10 {
                    let factor = if row & (512 >> i) == 0 {
                        F::ONE.sub(pt[i])
                    } else {
                        pt[i]
                    };
                    prod = prod.mul(factor);
                    i += 1;
                }
                prod
            }
            4 => {
                if j % 16 >= 14 {
                    return F::ZERO;
                }
                let i = match j {
                    64..=319 => (j - 64) / 32,
                    960..=1023 => 8 + (j - 960) / 32,
                    _ => return F::ZERO,
                };
                self.points[0][i].pow((j % 16 + 14 * ((j / 16) % 2)) as u64)
            }
            5 | 6 | 7 => {
                let base = 20 * (kind - 5);
                let mut prod = self.wide_factors[base + (j & 3)];
                let mut d = 1;
                while d < 5 {
                    prod = prod.mul(self.wide_factors[base + 4 * d + ((j >> (2 * d)) & 3)]);
                    d += 1;
                }
                prod
            }
            _ => F::ZERO,
        }
    }

    pub fn dual_raw_g(&self, kind: usize, j: usize, fold: &[G; 2]) -> G {
        let a = powers_g::<4>(fold[0]);
        let b = powers_g::<4>(fold[1]);
        let mut sum = G::ZERO;
        let mut s = 0;
        while s < 16 {
            let ab = a[PERM[s % 4]].mul(b[PERM[s / 4]]);
            sum = sum.add(ab.mul_f(self.raw(kind, 16 * j + s)));
            s += 1;
        }
        sum.mul_m31(QUARTER.mul(QUARTER))
    }

    pub fn materialize(&self, kappa: F) -> Vec<F> {
        let mut out = Vec::with_capacity(1024);
        for j in 0..1024 {
            let parts: [F; 8] = core::array::from_fn(|k| self.raw(k, j));
            out.push(kappa_sum_f(kappa, &parts));
        }
        out
    }

    #[inline(never)]
    pub fn at_table_g(
        &self,
        fold: [G; 2],
        kappa: F,
        r: [F; 6],
        eq: &[F; 64],
        digits: &[[F; 4]; 3],
    ) -> G {
        let kpow = powers_f::<8>(kappa);
        let mut m = [[F::ZERO; 4]; 4];
        accum_inactive_and_mask_f(&mut m, &self.points[0], eq, kpow[4]);

        let mut k = 0;
        while k < 3 {
            let base = 20 * k;
            let mut prod_f = F::ONE;
            let mut d = 0;
            while d < 3 {
                let off = base + 4 * (d + 2);
                let dot = digits[d][0]
                    .add(digits[d][1].mul(self.wide_factors[off + 1]))
                    .add(digits[d][2].mul(self.wide_factors[off + 2]))
                    .add(digits[d][3].mul(self.wide_factors[off + 3]));
                prod_f = if d == 0 { dot } else { prod_f.mul(dot) };
                d += 1;
            }
            let sc = prod_f.mul(kpow[5 + k]);
            let u1 = self.wide_factors[base + 1];
            let u2 = self.wide_factors[base + 2];
            let u3 = self.wide_factors[base + 3];
            let sv = [
                sc,
                sc.mul(self.wide_factors[base + 5]),
                sc.mul(self.wide_factors[base + 6]),
                sc.mul(self.wide_factors[base + 7]),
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
            let q = &self.points[k];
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
}
'''


F5W24_VERIFY_RS = r'''//! Native quintic F semantic transcript, simultaneous 3-point OOD sampler,
//! G-aff opening transcript, and PreparedF5W24.

use alloc::boxed::Box;
use alloc::vec::Vec;
use aspis_core::field::decic::{gamma_sample_g, ordinary_sample_g, Decic as G};
use aspis_core::field::quintic::{
    circle_point_from_param_f, fold_m31, gamma_sample_f, ordinary_sample_f, red1, red_u64,
    DenseDot, Quintic as F, QuinticCirclePoint, P_U32,
};
use aspis_core::Digest32;
use aspis_statement::pool_v1::f5w24_terminal::terminal_f5w24;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;
use crate::f5w24_format::{
    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FINAL, OFF_FOLDED_ROOT,
    OFF_INACTIVE, OFF_OOD, OFF_OPENINGS, OFF_ROUND0, OFF_SEMANTIC, SEMANTIC_PREFIX_BYTES,
};
use crate::f5w24_weights::field_f;
use crate::r1_wire;
use crate::transport::Variant;
use crate::verifier::Error;

pub const OOD_MAX_ATTEMPTS: u8 = 16;

pub struct TranscriptF5<H: Digest32> {
    pub state: [u8; 32],
    hash: H,
}

impl<H: Digest32> TranscriptF5<H> {
    pub fn new(hash: H, semantic_state: [u8; 32], variant: Variant) -> Self {
        let domain: &[u8] = b"UNPROVED:V2:F5G:PRIVATE-SALTED:P3";
        Self {
            state: hash.digest(&[domain, &[variant.tag()], &semantic_state]),
            hash,
        }
    }

    pub fn resume(hash: H, state: [u8; 32]) -> Self {
        Self { state, hash }
    }

    pub fn absorb(&mut self, row: u8, payload: &[u8]) {
        self.state = self.hash.digest(&[
            &self.state,
            &[0, 0xa0 + row],
            &(payload.len() as u32).to_le_bytes(),
            payload,
        ]);
    }

    pub fn block(&mut self, row: u8, payload: &[u8]) -> [u8; 32] {
        self.absorb(row, payload);
        let block = self.hash.digest(&[&self.state, &[1]]);
        self.state = self.hash.digest(&[&self.state, &[2]]);
        block
    }

    pub fn scalar_f(&mut self, row: u8, payload: &[u8], nonzero: bool) -> F {
        let block = self.block(row, payload);
        if nonzero {
            gamma_sample_f(&block)
        } else {
            ordinary_sample_f(&block)
        }
    }

    #[inline(never)]
    pub fn scalar_g(&mut self, row: u8, payload: &[u8], nonzero: bool) -> G {
        self.absorb(row, payload);
        let b0 = self.hash.digest(&[&self.state, &[1, 0]]);
        let b1 = self.hash.digest(&[&self.state, &[1, 1]]);
        self.state = self.hash.digest(&[&self.state, &[2]]);
        if nonzero {
            gamma_sample_g(&b0, &b1)
        } else {
            ordinary_sample_g(&b0, &b1)
        }
    }

    /// Independent affine column-batching coefficients g[0] = 1, g[1..30] in G
    /// drawn from 58 domain-separated SHA-256 blocks off one absorbed row-30 state.
    #[inline(never)]
    pub fn sample_affine_g(&mut self, row: u8, payload: &[u8]) -> [G; COLS] {
        self.absorb(row, payload);
        let mut out = [G::ZERO; COLS];
        out[0] = G::ONE;
        let mut j = 1usize;
        while j < COLS {
            let idx = j as u8;
            let b0 = self.hash.digest(&[&self.state, &[1, idx, 0]]);
            let b1 = self.hash.digest(&[&self.state, &[1, idx, 1]]);
            out[j] = ordinary_sample_g(&b0, &b1);
            j += 1;
        }
        self.state = self.hash.digest(&[&self.state, &[2]]);
        out
    }

    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; 17], Error> {
        let mut inner = crate::transcript::Transcript::resume(self.hash, self.state);
        let q = inner.queries(row, payload)?;
        self.state = inner.state;
        Ok(q)
    }
}

/// Simultaneous 3-point OOD circle sampler over F \ M31 (OOD.md Section 7).
/// Absorbs r27 once, draws (z0, z1, z2) atomically with tags [1, draw_idx, counter],
/// enforces pairwise distinctness, and advances once with [2, c0, c1, c2].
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

#[inline(never)]
pub fn decode_f_slice(bytes: &[u8], count: usize) -> Result<Vec<F>, Error> {
    if bytes.len() != count * F_BYTES {
        return Err(Error::Semantic);
    }
    let mut out = aspis_core::r0::heap::filled(count, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut bad = 0u32;
    for (dst, b) in out.iter_mut().zip(bytes.chunks_exact(20)) {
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
        *dst = F([l0, l1, l2, l3, l4]);
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    Ok(out)
}

#[inline(never)]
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
}

#[inline(never)]
pub fn read_state_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    if sem_prefix.len() != SEMANTIC_PREFIX_BYTES {
        return Err(Error::Semantic);
    }
    let public_bytes = public.encode_public_bytes().map_err(|_| Error::Semantic)?;
    let root = &sem_prefix[..32];
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        root,
    ]);
    let mut wide = [F::ZERO; 17];
    let mut alpha = [F::ZERO; 10];
    let mut running = F::ZERO;
    let mut at = 32usize;
    for row in 0..17u8 {
        let size = row_shape_f5(row).ok_or(Error::Semantic)?.1;
        let end = at + 5 + size;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let sample = ordinary_sample_f(&block);
        state = hash.digest(&[&absorbed, &[2]]);
        at = end;
        match row {
            0..=3 => wide[13 + row as usize] = sample,
            4 => wide[12] = sample,
            _ => {
                wide[(row - 5) as usize] = sample;
                if row == 16 {
                    running = F::from_le_bytes(payload).ok_or(Error::Semantic)?;
                }
            }
        }
    }
    for row in 17..27u8 {
        let end = at + 5 + 27 * F_BYTES;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let x = ordinary_sample_f(&block);
        state = hash.digest(&[&absorbed, &[2]]);
        at = end;
        let i = (row - 17) as usize;
        alpha[i] = x;
        running = wide_round_f5(payload, running, x)?;
    }
    let tail = &sem_prefix[at..];
    let payload27 = parse_record_f5(27, tail)?;
    let values = decode_f_slice(payload27, 4 * COLS)?;
    let claims: &[[F; COLS]; 3] = values[..3 * COLS]
        .as_chunks::<COLS>()
        .0
        .try_into()
        .map_err(|_| Error::Semantic)?;
    let terminal = terminal_f5w24(public, claims, &alpha, &wide)
        .map_err(|_| Error::Semantic)?;
    let mask = values[3 * COLS + 29];
    if running != mask.add(wide[11].mul(terminal)) {
        return Err(Error::Semantic);
    }
    Ok((alpha, values, state))
}

pub struct PreparedF5W24 {
    pub roots: [[u8; 32]; 2],
    pub kappa: F,
    pub alpha: [G; 2],
    pub rho: F,
    pub queries: [u32; 17],
    pub point_alpha: Box<[F; 10]>,
    pub z: [QuinticCirclePoint; 3],
    pub claim: G,
    pub state: [u8; 32],
}

/// Commuted G claim batching: pull kappa (in F) inside g[j] (in G).
///   claim = inactive + kappa * (h_0 + sum_{j=1}^{29} g[j] * h_j),
/// where h_j = sum_{k=0}^6 kappa^k * V_{k+1, j} is computed purely in F,
/// followed by two sequential 29-term F::DenseDot passes (lo then hi).
#[inline(never)]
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

impl PreparedF5W24 {
    #[inline(never)]
    pub fn from_proof<H: Digest32>(
        public: &PairForestTerminalStatement24,
        proof: &[u8],
        hash: H,
        g: &mut [G; COLS],
    ) -> Result<Box<Self>, Error> {
        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];
        let (point, values, state) = read_state_f5(public, sem_prefix, hash)?;
        let r27_len = 5 + 4 * COLS * F_BYTES;
        let r27 = &sem_prefix[SEMANTIC_PREFIX_BYTES - r27_len..];
        let (z, state) = sample_ood_f_simul(state, r27, hash).ok_or(Error::Semantic)?;

        // c1_root at sem_prefix[0..32]; rows 0..=3 (20 B) + row 4 header (5 B) -> c2_root at [57..89].
        let roots = [
            sem_prefix[..32].try_into().unwrap(),
            sem_prefix[57..89].try_into().unwrap(),
        ];

        let ood_bytes = &proof[OFF_OOD..OFF_INACTIVE];
        let inactive = G::from_le_bytes(&proof[OFF_INACTIVE..OFF_ROUND0]).ok_or(Error::Parse)?;
        let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];
        let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];
        let final_message = &proof[OFF_FINAL..OFF_OPENINGS];

        let mut t = TranscriptF5::new(hash, state, Variant::S2);
        *g = t.sample_affine_g(30, ood_bytes);
        let kappa = t.scalar_f(31, &proof[OFF_INACTIVE..OFF_ROUND0], false);
        let alpha0 = t.scalar_g(32, round0, false);
        let alpha1 = t.scalar_g(33, folded_and_r1, false);
        let queries = t.queries(34, final_message)?;
        let rho = t.scalar_f(35, &[], false);

        let claim = batch_parts_and_horner_g_commuted(g, &values, ood_bytes, inactive, kappa);
        Ok(Box::new(Self {
            roots,
            kappa,
            alpha: [alpha0, alpha1],
            rho,
            queries,
            point_alpha: Box::new(point),
            z,
            claim,
            state: t.state,
        }))
    }
}
'''


F5W24_ONE_TX_RS = r'''//! Integrated Binary (F5H-A2T) + Hybrid G-aff + simultaneous-OOD one-tx verifier and prover packer.

use alloc::vec::Vec;
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{
    fold_m31, red_u64, DenseDot, Quintic as F, P_U64,
};
use aspis_core::field::M31;
use aspis_core::r0::{domain, merkle};
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;
use crate::f5w24_format::{
    canonical_scan_f5, parse_shape_f5, slot_offset, BASE_COLS, C1_LEAF_BYTES, C1_POINT_BYTES,
    C2_LEAF_BYTES, C2_POINT_BYTES, CERTIFICATE_BYTES, COLS, FOLDED_LEAF_BYTES, GEOMETRY_BYTES,
    OFF_CERTIFICATE, OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_NODES, OFF_OPENINGS, OFF_ROUND0,
    OFF_ROUND1, OPENING_BYTES, QUERIES,
};
use crate::f5w24_verify::{PreparedF5W24, TranscriptF5};
use crate::f5w24_weights::{field_f, field_g, powers_f, PointWeightsF5W24};
use crate::multiproof;
use crate::verifier::{Error, Observer};
use crate::weights::QUARTER;

pub mod format {
    pub use crate::f5w24_format::{MAGIC, PROOF_BYTES, SLOT_NODES};
}

const ROW_CLAIMS: u8 = 49;
const ROW_ROUND: u8 = 50;

pub struct QueryGeometryF5 {
    pub inverses: Vec<[M31; 5]>,
    pub line_z: Vec<M31>,
}

#[inline(never)]
pub fn checked_geometry_f5(queries: &[u32; QUERIES], hints: &[u8]) -> Result<QueryGeometryF5, Error> {
    if hints.len() != GEOMETRY_BYTES {
        return Err(Error::Parse);
    }
    let mut inverses = Vec::with_capacity(QUERIES);
    let mut line_z = Vec::with_capacity(QUERIES);
    for (&query, row) in queries.iter().zip(hints.chunks_exact(20)) {
        let u = query as usize;
        let fibre = domain::FibreIndex::new(u).map_err(|_| Error::Query)?;
        let domain::Point { x: circle_x, y: circle_y } = crate::fast_domain::fibre_point(fibre);
        let line_x =
            crate::fast_domain::line_node(domain::FibreIndex::new(u / 4 * 4).map_err(|_| Error::Query)?);
        let line_y = crate::fast_domain::line_node(
            domain::FibreIndex::new(u / 4 * 4 + 3).map_err(|_| Error::Query)?,
        );
        let z = line_x.mul(line_x).double().sub(M31::ONE);
        let check = |d: M31, bytes: &[u8]| -> Result<M31, Error> {
            let x = M31(u32::from_le_bytes(bytes.try_into().map_err(|_| Error::Parse)?));
            if x.0 >= aspis_core::field::P || x.mul(d) != M31::ONE {
                return Err(Error::Query);
            }
            Ok(x)
        };
        inverses.push([
            check(circle_x, &row[0..4])?,
            check(circle_y, &row[4..8])?,
            check(line_x, &row[8..12])?,
            check(line_y, &row[12..16])?,
            check(z, &row[16..20])?,
        ]);
        line_z.push(z);
    }
    Ok(QueryGeometryF5 { inverses, line_z })
}

struct ProjectedF5 {
    circle: Vec<[F; 4]>,
    line: Vec<[F; 2]>,
}

#[inline(never)]
fn projected_f5(w: &[F; QUERIES], geo: &QueryGeometryF5) -> Result<ProjectedF5, Error> {
    let mut circle = Vec::with_capacity(QUERIES);
    let mut line = Vec::with_capacity(QUERIES);
    for i in 0..QUERIES {
        let [ix, iy, _, _, lz] = geo.inverses[i];
        let r = w[i].mul_m31(QUARTER);
        let ixiy = ix.mul(iy);
        circle.push([r, r.mul_m31(iy), r.mul_m31(ix), r.mul_m31(ixiy)]);
        line.push([r, r.mul_m31(lz)]);
    }
    Ok(ProjectedF5 { circle, line })
}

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

#[inline(never)]
pub fn joint_base_g(
    openings: &[u8],
    g: &[G; COLS],
    circle: &[[F; 4]],
) -> Result<[G; 4], Error> {
    const LANES: usize = BASE_COLS + 15; // 42 M31 lanes: 0..27 base, 27..32 D, 32..37 H1, 37..42 H2
    let mut raw = aspis_core::r0::heap::filled(20 * LANES, 0u64).map_err(|_| Error::Allocation)?;
    let acc: &mut [u64] = raw.as_mut_slice();
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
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
        let q = &openings[i * OPENING_BYTES + FOLDED_OFF..i * OPENING_BYTES + FOLDED_OFF + FOLDED_LEAF_BYTES];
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

#[inline(never)]
fn finish_relation_round_g(round_bytes: &[u8], alpha: G, claim: G) -> Result<G, Error> {
    let c0 = field_g(round_bytes, 0);
    let c1 = field_g(round_bytes, 1);
    let c2 = field_g(round_bytes, 2);
    let c3 = field_g(round_bytes, 3);
    // Reconstruct omitted c4 from c0 + c4 = claim * QUARTER.
    let c4 = claim.mul_m31(QUARTER).sub(c0);
    let c5 = field_g(round_bytes, 4);
    let c6 = field_g(round_bytes, 5);
    let acc = c6
        .mul_add(alpha, c5)
        .mul_add(alpha, c4)
        .mul_add(alpha, c3)
        .mul_add(alpha, c2)
        .mul_add(alpha, c1)
        .mul_add(alpha, c0);
    Ok(acc)
}

#[inline(never)]
fn final_rounds_g<H: Digest32>(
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
        r[b] = t.scalar_f(ROW_ROUND + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_f_add(r[b], c1).mul_f_add(r[b], c0);
    }
    Ok((current, r))
}

#[inline(never)]
fn equality_tables_f5(r: &[F; 6]) -> Result<(Vec<F>, [[F; 4]; 3]), Error> {
    let mut eq = aspis_core::r0::heap::filled(64, F::ZERO).map_err(|_| Error::Allocation)?;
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
    Ok((eq, digits))
}

#[inline(never)]
fn final_message_at_g(final_message: &[u8], eq: &[F; 64]) -> G {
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

#[inline(never)]
fn query_weight_mle_pairs_f5(
    geo: &QueryGeometryF5,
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
        let z = geo.line_z[i];
        let mut node = z.mul(z).double().sub(M31::ONE);
        let mut product = F::ONE;
        for q in 0..3 {
            let a0 = node.sub(M31::ONE);
            node = node.mul(node).double().sub(M31::ONE);
            let a1 = node.sub(M31::ONE);
            if q < 2 {
                node = node.mul(node).double().sub(M31::ONE);
            }
            let (x0, x1, x01) = (
                u64::from(a0.0),
                u64::from(a1.0),
                u64::from(a0.mul(a1).0),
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

fn claims_bytes_g(claim: G, rhs2: G) -> [u8; 80] {
    let mut out = [0u8; 80];
    out[..40].copy_from_slice(&claim.to_le_bytes());
    out[40..80].copy_from_slice(&rhs2.to_le_bytes());
    out
}

#[inline(never)]
fn final_sumcheck_checks_f5<H: Digest32>(
    p: &PreparedF5W24,
    final_message: &[u8],
    claim: G,
    rhs2: G,
    geo: &QueryGeometryF5,
    certificate: &[u8],
    hash: H,
    powers: &[F; QUERIES],
) -> Result<(), Error> {
    let mut t = TranscriptF5::resume(hash, p.state);
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_g(claim, rhs2), false);
    let (current, r) = final_rounds_g(&mut t, certificate, claim.add(rhs2.mul_f(lambda)))?;
    let (eq_buf, digits) = equality_tables_f5(&r)?;
    let eq: &[F; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;
    let f_at = final_message_at_g(final_message, eq);
    let weights = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;
    let w_at = weights.at_table_g(p.alpha, p.kappa, r, eq, &digits);
    let q_at = query_weight_mle_pairs_f5(geo, &r, &digits, powers);
    let combined = w_at.add_f(q_at.mul(lambda));
    if f_at.mul(combined) != current {
        return Err(Error::Relation);
    }
    Ok(())
}

#[inline(always)]
fn batch_leaf_f5<H: Digest32>(hash: H, tree: usize, q: &[u8]) -> [u8; 32] {
    match tree {
        0 => private_leaf_hash_with_digest(
            hash,
            merkle::C1_TAG,
            &q[..C1_LEAF_BYTES],
            q[C1_LEAF_BYTES + C2_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES + 32]
                .try_into()
                .unwrap(),
        ),
        1 => private_leaf_hash_with_digest(
            hash,
            merkle::C2_TAG,
            &q[C1_LEAF_BYTES..C1_LEAF_BYTES + C2_LEAF_BYTES],
            q[C1_LEAF_BYTES + C2_LEAF_BYTES + 32..C1_LEAF_BYTES + C2_LEAF_BYTES + 64]
                .try_into()
                .unwrap(),
        ),
        _ => {
            const FOLD_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
            private_leaf_hash_with_digest(
                hash,
                0x72,
                &q[FOLD_OFF..FOLD_OFF + FOLDED_LEAF_BYTES],
                q[FOLD_OFF + FOLDED_LEAF_BYTES..FOLD_OFF + FOLDED_LEAF_BYTES + 32]
                    .try_into()
                    .unwrap(),
            )
        }
    }
}

#[inline(never)]
pub fn verify_parents_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val: &mut [[u8; 32]; QUERIES],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    if n == 0 || n > QUERIES || ix[n - 1] >= (1u32 << 24) {
        return Err(Error::Parse);
    }
    let mut chk = 1usize;
    while chk < n {
        if ix[chk - 1] >= ix[chk] {
            return Err(Error::Parse);
        }
        chk += 1;
    }
    let mut at = 0usize;
    let prefix2: [u8; 2] = [0x52, 2];
    let mut tmp = [0u8; 32];
    for _level in 0..24 {
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let parent = ix[i] >> 1;
            if i + 1 < n && (ix[i + 1] >> 1) == parent {
                if (ix[i] & 1) != 0 || (ix[i + 1] & 1) != 1 {
                    return Err(Error::Parse);
                }
                hash.digest_into(&[&prefix2, &val[i], &val[i + 1]], &mut tmp);
                val[w] = tmp;
                ix[w] = parent;
                w += 1;
                i += 2;
            } else {
                let sib = nodes.get(at..at + 32).ok_or(Error::Parse)?;
                if (ix[i] & 1) == 0 {
                    hash.digest_into(&[&prefix2, &val[i], sib], &mut tmp);
                } else {
                    hash.digest_into(&[&prefix2, sib, &val[i]], &mut tmp);
                }
                val[w] = tmp;
                at += 32;
                ix[w] = parent;
                w += 1;
                i += 1;
            }
        }
        n = w;
    }
    if n != 1 || ix[0] != 0 || val[0] != *root {
        return Err(Error::Merkle);
    }
    if nodes[at..]
        .chunks_exact(8)
        .any(|b| u64::from_le_bytes(b.try_into().unwrap()) != 0)
    {
        return Err(Error::Parse);
    }
    Ok(())
}

fn merged_keys_f5(queries: &[u32; QUERIES]) -> [u64; QUERIES] {
    let mut keys = [0u64; QUERIES];
    for i in 0..QUERIES {
        keys[i] = (u64::from(queries[i]) << 8) | i as u64;
    }
    for i in 1..QUERIES {
        let mut j = i;
        while j > 0 && keys[j - 1] > keys[j] {
            keys.swap(j - 1, j);
            j -= 1;
        }
    }
    keys
}

#[inline(always)]
fn merged_tree_f5<H: Digest32>(
    proof: &[u8],
    keys: &[u64; QUERIES],
    root: &[u8; 32],
    tree: usize,
    hash: H,
) -> Result<(), Error> {
    let mut idx = [0u32; multiproof::MAX_MERGED];
    let mut val = [[0u8; 32]; multiproof::MAX_MERGED];
    let mut d = 0usize;
    for &key in keys {
        let index = (key >> 8) as u32;
        let qi = (key & 0xff) as usize;
        let q = &proof[OFF_OPENINGS + qi * OPENING_BYTES..OFF_OPENINGS + (qi + 1) * OPENING_BYTES];
        let leaf = batch_leaf_f5(hash, tree, q);
        if d > 0 && idx[d - 1] == index {
            if val[d - 1] != leaf {
                return Err(Error::Merkle);
            }
            continue;
        }
        idx[d] = index;
        val[d] = leaf;
        d += 1;
    }
    let nodes = &proof[slot_offset(tree)..slot_offset(tree + 1)];
    verify_parents_f5(hash, root, &mut idx, &mut val, d, nodes)
}

#[inline(never)]
fn merged_merkle_f5<H: Digest32>(
    proof: &[u8],
    p: &PreparedF5W24,
    folded_root: &[u8; 32],
    hash: H,
) -> Result<(), Error> {
    let mut keys = merged_keys_f5(&p.queries);
    merged_tree_f5(proof, &keys, &p.roots[0], 0, hash)?;
    merged_tree_f5(proof, &keys, &p.roots[1], 1, hash)?;
    for k in &mut keys {
        *k = ((*k >> 10) << 8) | (*k & 255);
    }
    merged_tree_f5(proof, &keys, folded_root, 2, hash)
}

#[inline(never)]
pub fn verify_unobserved<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    parse_shape_f5(proof)?;
    canonical_scan_f5(proof)?;
    let mut g = [G::ZERO; COLS];
    let p = PreparedF5W24::from_proof(public, proof, hash, &mut g)?;
    let geo = checked_geometry_f5(&p.queries, &proof[OFF_GEOMETRY..])?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_g(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_g(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_g(&proof[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_g(&proof[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;
    final_sumcheck_checks_f5(
        &p,
        &proof[OFF_FINAL..OFF_OPENINGS],
        claim1,
        rhs2,
        &geo,
        &proof[OFF_CERTIFICATE..OFF_CERTIFICATE + CERTIFICATE_BYTES],
        hash,
        &w,
    )?;
    let folded_root: [u8; 32] = proof[OFF_FOLDED_ROOT..OFF_ROUND1].try_into().unwrap();
    merged_merkle_f5(proof, &p, &folded_root, hash)
}

#[inline(always)]
pub fn verify<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
    _obs: Observer,
) -> Result<(), Error> {
    verify_unobserved(public, proof, hash)
}

#[cfg(feature = "prover")]
pub fn compute_geometry_hints_f5(queries: &[u32; QUERIES]) -> Result<Vec<u8>, Error> {
    use aspis_core::r0::CodeField;
    let mut out = Vec::with_capacity(GEOMETRY_BYTES);
    for &query in queries {
        let u = query as usize;
        let fibre = domain::FibreIndex::new(u).map_err(|_| Error::Query)?;
        let domain::Point { x: circle_x, y: circle_y } = crate::fast_domain::fibre_point(fibre);
        let line_x =
            crate::fast_domain::line_node(domain::FibreIndex::new(u / 4 * 4).map_err(|_| Error::Query)?);
        let line_y = crate::fast_domain::line_node(
            domain::FibreIndex::new(u / 4 * 4 + 3).map_err(|_| Error::Query)?,
        );
        let z = line_x.mul(line_x).double().sub(M31::ONE);
        for d in [circle_x, circle_y, line_x, line_y, z] {
            let inv = d.try_inv().ok_or(Error::Query)?;
            out.extend_from_slice(&inv.0.to_le_bytes());
        }
    }
    Ok(out)
}

#[cfg(feature = "prover")]
pub fn build_certificate_and_hints_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    prefix_with_nodes: &[u8],
    hash: H,
) -> Result<Vec<u8>, Error> {
    if prefix_with_nodes.len() != OFF_CERTIFICATE {
        return Err(Error::Parse);
    }
    let mut g = [G::ZERO; COLS];
    let mut buf = Vec::with_capacity(crate::f5w24_format::PROOF_BYTES);
    buf.extend_from_slice(prefix_with_nodes);
    buf.resize(crate::f5w24_format::PROOF_BYTES, 0);
    let p = PreparedF5W24::from_proof(public, &buf, hash, &mut g)?;
    let hints = compute_geometry_hints_f5(&p.queries)?;
    let geo = checked_geometry_f5(&p.queries, &hints)?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &buf[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_g(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_g(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_g(&buf[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_g(&buf[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;

    let weights = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;
    let kp = powers_f::<8>(p.kappa);
    let final_msg = &buf[OFF_FINAL..OFF_OPENINGS];
    let mut f: Vec<G> = (0..64).map(|j| field_g(final_msg, j)).collect();
    let relation: Vec<G> = (0..64)
        .map(|j| {
            let mut acc = G::ZERO;
            for k in 0..8 {
                acc = acc.add(weights.dual_raw_g(k, j, &p.alpha).mul_f(kp[k]));
            }
            acc
        })
        .collect();
    let mut query = alloc::vec![F::ZERO; 64];
    for i in 0..QUERIES {
        let z = geo.line_z[i];
        let mut node = z.mul(z).double().sub(M31::ONE);
        let mut basis = [M31::ONE; 64];
        let mut n = 1usize;
        for _ in 0..6 {
            for j in 0..n {
                basis[n + j] = basis[j].mul(node);
            }
            node = node.mul(node).double().sub(M31::ONE);
            n *= 2;
        }
        for j in 0..64 {
            query[j] = query[j].add(w[i].mul_m31(basis[j]));
        }
    }

    let mut t = TranscriptF5::resume(hash, p.state);
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_g(claim1, rhs2), false);
    let mut u: Vec<G> = (0..64)
        .map(|j| relation[j].add_f(lambda.mul(query[j])))
        .collect();
    let half = M31(1 << 30);
    let mut cert = Vec::with_capacity(CERTIFICATE_BYTES);
    for b in 0..6 {
        let n = f.len() / 2;
        let (mut s0, mut s1, mut s2) = (G::ZERO, G::ZERO, G::ZERO);
        for m in 0..n {
            s0 = s0.add(f[2 * m].mul(u[2 * m]));
            s1 = s1.add(f[2 * m + 1].mul(u[2 * m + 1]));
            let f2 = f[2 * m + 1].double().sub(f[2 * m]);
            let u2 = u[2 * m + 1].double().sub(u[2 * m]);
            s2 = s2.add(f2.mul(u2));
        }
        let c2 = s2.sub(s1).sub(s1).add(s0).mul_m31(half);
        cert.extend_from_slice(&s0.to_le_bytes());
        cert.extend_from_slice(&c2.to_le_bytes());
        let r = t.scalar_f(ROW_ROUND + b as u8, &cert[80 * b..80 * b + 80], false);
        f = (0..n)
            .map(|m| f[2 * m].add(f[2 * m + 1].sub(f[2 * m]).mul_f(r)))
            .collect();
        u = (0..n)
            .map(|m| u[2 * m].add(u[2 * m + 1].sub(u[2 * m]).mul_f(r)))
            .collect();
    }
    buf[OFF_CERTIFICATE..OFF_GEOMETRY].copy_from_slice(&cert);
    buf[OFF_GEOMETRY..].copy_from_slice(&hints);
    Ok(buf)
}
'''


F5W24_RANK_RS = r'''//! Fixed-challenge F-linear rank probe and prover guard for Hybrid (F, G) masking.
//!
//! Because H1, H2, and D are committed over F while opening batching (g[27..30]) and
//! fold challenges (alpha0, alpha1) lie in G = F[Y]/(Y^2 + 1), each G-valued batched
//! observation splits into two F-linear equations (lo and hi coordinates) on the
//! 3,072 F-coordinates of (H1, H2, D).
//!
//! Verifies:
//! 1. Unconditional round-and-terminal F-rank of the 280-entry single-column F mask D:
//!    [271, 1, 271].
//! 2. Joint (H1, H2, D) F-linear opening-map rank (520 x 3,072 over F: 228 individual
//!    F-rows + 2 x 146 batched G-rows split into lo/hi F-rows):
//!    r[1] == r[0] + 1 && r[2] == r[1].
//! 3. Per-column M31 trace rank guard across all 27 base columns (27 x 103).

use alloc::{vec, vec::Vec};
use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::Quintic as F;
use aspis_core::field::M31;
use aspis_core::r0::domain::FibreIndex;
use aspis_core::r0::CodeField;
use aspis_core::Digest32;
use aspis_statement::pool_v1::f5w24_types::PairForestTerminalStatement24;
use crate::f5w24_format::COLS;
use crate::f5w24_verify::PreparedF5W24;
use crate::f5w24_weights::{powers_g, PointWeightsF5W24};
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

pub fn fold_g(q: &[G], alpha: G, dual: bool) -> Vec<G> {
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

pub fn fold_f_to_g_dual(q: &[F], alpha: G) -> Vec<G> {
    let count = q.len() / 4;
    let mut out = Vec::with_capacity(count);
    for i in 0..count {
        let at = 4 * i;
        let t1 = alpha.mul_f(q[at + 1]).add_f(q[at + 2]);
        let t2 = alpha.mul(t1).add_f(q[at + 3]);
        let val = alpha.mul(t2).add_f(q[at]).mul_m31(QUARTER);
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

fn eliminate_groups_flat_f5(
    m: &mut [F],
    rows: usize,
    cols: usize,
    classes: &[u8],
    num_groups: usize,
) -> Vec<usize> {
    let mut rank = 0usize;
    let mut out = vec![0usize; num_groups];
    let mut nonzero_cols = Vec::with_capacity(cols);
    for group in 0..num_groups {
        for j in 0..cols {
            if classes[j] as usize != group {
                continue;
            }
            let Some(i) = (rank..rows).find(|&i| m[i * cols + j] != F::ZERO) else {
                continue;
            };
            if i != rank {
                let r_off = rank * cols;
                let i_off = i * cols;
                for k in 0..cols {
                    m.swap(r_off + k, i_off + k);
                }
            }
            let (top, rest) = m.split_at_mut((rank + 1) * cols);
            let p = &mut top[rank * cols..(rank + 1) * cols];
            let inv = p[j].try_inv().unwrap();
            nonzero_cols.clear();
            for k in 0..cols {
                if p[k] != F::ZERO {
                    p[k] = p[k].mul(inv);
                    nonzero_cols.push(k);
                }
            }
            for row in rest.chunks_exact_mut(cols) {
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

/// Joint (H1, H2, D) F-linear opening-map rank on spare S (2,378), selected D mask (280),
/// and active H1/H2 copy rows (414). Single flat 520 x 3,072 Vec<F> (~30.5 MiB).
pub fn ranks_joint_g(
    w: &PointWeightsF5W24,
    weights: &[F],
    g_ext: [G; 3], // [g[27] (H1), g[28] (H2), g[29] (D)]
    alpha: [G; 2],
    queries: &[u32],
) -> [usize; 3] {
    let active = |j: usize| w.raw(0, j) == F::ZERO;
    assert_eq!(queries.len(), 17);
    assert_eq!((0..1024).filter(|&j| active(j)).count(), 207);
    assert_eq!((0..1024).filter(|&j| selected(j)).count(), 280);
    assert!((0..1024).all(|j| !selected(j) || !active(j)));

    const ROWS: usize = 520;
    const NCOLS: usize = 3072;
    let mut m = vec![F::ZERO; ROWS * NCOLS];
    let mut row_idx = 0usize;

    fn push_indiv(m: &mut [F], row_idx: &mut usize, buf: &[F; 1024]) {
        m[*row_idx * NCOLS..*row_idx * NCOLS + 1024].copy_from_slice(buf);
        *row_idx += 1;
        m[*row_idx * NCOLS + 1024..*row_idx * NCOLS + 2048].copy_from_slice(buf);
        *row_idx += 1;
        m[*row_idx * NCOLS + 2048..*row_idx * NCOLS + 3072].copy_from_slice(buf);
        *row_idx += 1;
    }
    fn push_batch_g(m: &mut [F], row_idx: &mut usize, buf: &[G; 1024], g_ext: [G; 3]) {
        let base_lo = *row_idx * NCOLS;
        let base_hi = (*row_idx + 1) * NCOLS;
        for j in 0..1024 {
            let x = buf[j];
            if x != G::ZERO {
                let c0 = x.mul(g_ext[0]);
                let c1 = x.mul(g_ext[1]);
                let c2 = x.mul(g_ext[2]);
                m[base_lo + j] = c0.lo;
                m[base_lo + 1024 + j] = c1.lo;
                m[base_lo + 2048 + j] = c2.lo;
                m[base_hi + j] = c0.hi;
                m[base_hi + 1024 + j] = c1.hi;
                m[base_hi + 2048 + j] = c2.hi;
            }
        }
        *row_idx += 2;
    }
    fn push_batch_f(m: &mut [F], row_idx: &mut usize, buf: &[F; 1024], g_ext: [G; 3]) {
        let base_lo = *row_idx * NCOLS;
        let base_hi = (*row_idx + 1) * NCOLS;
        for j in 0..1024 {
            let x = buf[j];
            if x != F::ZERO {
                let c0 = g_ext[0].mul_f(x);
                let c1 = g_ext[1].mul_f(x);
                let c2 = g_ext[2].mul_f(x);
                m[base_lo + j] = c0.lo;
                m[base_lo + 1024 + j] = c1.lo;
                m[base_lo + 2048 + j] = c2.lo;
                m[base_hi + j] = c0.hi;
                m[base_hi + 1024 + j] = c1.hi;
                m[base_hi + 2048 + j] = c2.hi;
            }
        }
        *row_idx += 2;
    }

    let mut buf_f = [F::ZERO; 1024];
    let mut buf_g = [G::ZERO; 1024];
    let a = powers_g::<4>(alpha[0]);
    let b = powers_g::<4>(alpha[1]);

    // 1. 8 individual point-weight rows (24 F-rows)
    for k in 0..8 {
        for j in 0..1024 {
            buf_f[j] = w.raw(k, j);
        }
        push_indiv(&mut m, &mut row_idx, &buf_f);
    }
    // 2. 68 individual query fibre rows (204 F-rows)
    for &u in queries {
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            buf_f.fill(F::ZERO);
            for j in 0..256 {
                buf_f[4 * j + s] = F::from_m31(base[j]);
            }
            push_indiv(&mut m, &mut row_idx, &buf_f);
        }
    }
    // 3. 64 batched final-message rows in G (128 F-rows)
    for block in 0..64 {
        buf_g.fill(G::ZERO);
        for s in 0..16 {
            buf_g[16 * block + s] = a[s % 4].mul(b[s / 4]);
        }
        push_batch_g(&mut m, &mut row_idx, &buf_g, g_ext);
    }
    // 4. 68 batched folded-query rows in G (136 F-rows)
    for &u in queries {
        let base = basis_m31(line_node(FibreIndex::new(u as usize).unwrap()));
        for s in 0..4 {
            buf_g.fill(G::ZERO);
            for j in 0..64 {
                for t in 0..4 {
                    buf_g[16 * j + 4 * s + t] = a[t].mul_m31(base[4 * j]);
                }
            }
            push_batch_g(&mut m, &mut row_idx, &buf_g, g_ext);
        }
    }
    // 5. 14 batched fold-relation rows in G (28 F-rows)
    let next = fold_f_to_g_dual(weights, alpha[0]);
    for r in 0..7 {
        buf_f.fill(F::ZERO);
        for j in 0..1024 {
            for t in 0..4 {
                if j % 4 + PERM[t] == r {
                    buf_f[j] = weights[j / 4 * 4 + t];
                }
            }
        }
        push_batch_f(&mut m, &mut row_idx, &buf_f, g_ext);

        buf_g.fill(G::ZERO);
        for j in 0..1024 {
            for t in 0..4 {
                if j / 4 % 4 + PERM[t] == r {
                    buf_g[j] = a[j % 4].mul(next[j / 16 * 4 + t]);
                }
            }
        }
        push_batch_g(&mut m, &mut row_idx, &buf_g, g_ext);
    }
    assert_eq!(row_idx, ROWS);

    let classes: Vec<u8> = (0..NCOLS)
        .map(|j| {
            if j < 2048 {
                if active(j % 1024) { 2 } else { 0 }
            } else if selected(j - 2048) {
                1
            } else {
                0
            }
        })
        .collect();
    let res = eliminate_groups_flat_f5(&mut m, ROWS, NCOLS, &classes, 3);
    [res[0], res[1], res[2]]
}

/// Direct F-linear check of the 280-column additive mask round map R and terminal map T_mask = D(alpha).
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
    let n_f_kinds = 4 + ood_count;
    let q_base = 5 * n_f_kinds;
    let n_obs = q_base + 4 * queries.len();
    let mut raw = vec![vec![M31::ZERO; n_obs]; 1024];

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

pub fn check_proof_guard_f5<H: Digest32>(
    public: &PairForestTerminalStatement24,
    proof: &[u8],
    hash: H,
) -> Result<([usize; 3], [usize; 27]), Error> {
    let mut g = [G::ZERO; COLS];
    let p = PreparedF5W24::from_proof(public, proof, hash, &mut g)?;
    let w = PointWeightsF5W24::new(*p.point_alpha, &p.z)?;
    let r = ranks_joint_g(&w, &w.materialize(p.kappa), [g[27], g[28], g[29]], p.alpha, &p.queries);
    if !hiding_rank_f5(r) {
        return Err(Error::Rejected);
    }
    let (base_ranks, _) = trace_guard_w24(&w, &p.queries, p.z.len())?;
    Ok((r, base_ranks))
}
'''


def patch_field_rs(path: Path) -> None:
    text = path.read_text()
    if "pub mod decic;" not in text:
        anchor = "pub mod quintic;\npub use quintic::Quintic;\n"
        assert anchor in text, "quintic export not found in field.rs"
        text = text.replace(
            anchor,
            anchor + "pub mod decic;\npub use decic::Decic;\n",
            1,
        )
        path.write_text(text)


def patch_prover_rs(path: Path) -> None:
    text = path.read_text()

    # 1. Imports
    old_imp = """use aspis_core::field::quintic::{ordinary_sample_f, Quintic as F, QuinticCirclePoint};"""
    new_imp = """use aspis_core::field::decic::Decic as G;
use aspis_core::field::quintic::{ordinary_sample_f, Quintic as F, QuinticCirclePoint};"""
    assert old_imp in text, "quintic import not found in f5w24_prover.rs"
    text = text.replace(old_imp, new_imp, 1)

    old_rank_imp = """use crate::f5w24_rank::{fold_f5, hiding_rank_f5, ranks_joint_f5, selected, trace_guard_w24};
use crate::f5w24_verify::{sample_ood_f_one, TranscriptF5};
use crate::f5w24_weights::{powers_f, PointWeightsF5W24};"""
    new_rank_imp = """use crate::f5w24_rank::{fold_f_to_g_dual, fold_g, hiding_rank_f5, ranks_joint_g, selected, trace_guard_w24};
use crate::f5w24_verify::{sample_ood_f_simul, TranscriptF5};
use crate::f5w24_weights::PointWeightsF5W24;"""
    assert old_rank_imp in text, "rank/verify imports not found in f5w24_prover.rs"
    text = text.replace(old_rank_imp, new_rank_imp, 1)

    # 2. eval_q1_at -> G
    old_eval_q1 = """fn eval_q1_at(q1: &[F], u_idx: usize) -> F {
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
}"""
    new_eval_q1 = """fn eval_q1_at_g(q1: &[G], u_idx: usize) -> G {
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
    let mut acc = G::ZERO;
    for j in 0..256 {
        acc = acc.add(q1[j].mul_m31(basis[j]));
    }
    acc
}"""
    assert old_eval_q1 in text, "eval_q1_at not found"
    text = text.replace(old_eval_q1, new_eval_q1, 1)

    # 3. round_poly_f5 -> round_poly_gf and round_poly_gg, plus encode_g_slice
    old_rp = """fn round_poly_f5(q: &[F], w: &[F]) -> [F; 7] {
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
}"""
    new_rp = """fn round_poly_gf(q: &[G], w: &[F]) -> [G; 7] {
    assert_eq!(q.len(), w.len());
    let mut c = [G::ZERO; 7];
    for d in 0..q.len() / 4 {
        for s in 0..4 {
            for t in 0..4 {
                c[s + PERM[t]] = c[s + PERM[t]].add(q[4 * d + s].mul_f(w[4 * d + t]));
            }
        }
    }
    for x in &mut c {
        *x = x.mul_m31(QUARTER);
    }
    c
}

fn round_poly_gg(q: &[G], w: &[G]) -> [G; 7] {
    assert_eq!(q.len(), w.len());
    let mut c = [G::ZERO; 7];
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

fn encode_g_slice(vals: &[G]) -> Vec<u8> {
    let mut out = Vec::with_capacity(vals.len() * 40);
    for v in vals {
        out.extend_from_slice(&v.to_le_bytes());
    }
    out
}"""
    assert old_rp in text, "round_poly_f5 not found"
    text = text.replace(old_rp, new_rp, 1)

    # 4. commit_folded_f5 -> G leaves (160 B = 4 * 40 B)
    old_cf = """fn commit_folded_f5<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    q1: &[F],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = dom.len; // 4096 fibres -> 1024 folded leaves = 1 subtree!
    let mut word = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(n) {
        dom.fill_block(start);
        dom.eval_256_f(q1, &mut word, &mut scratch_f);
        let block_folded = n / 4;
        for sub in 0..(block_folded / SUBTREE_LEAVES) {
            let sub_local = sub * SUBTREE_LEAVES;
            let leaf_base = (start / 4) + sub_local;
            for k in 0..SUBTREE_LEAVES {
                let local_u = sub_local + k;
                let u = leaf_base + k;
                for s in 0..4 {
                    buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * local_u + s].to_le_bytes());
                }
                let salt = salt_at(hash, salt_seed, u);
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salt);
            }
            top_leaves[leaf_base >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(word);
    drop(scratch_f);"""
    new_cf = """fn commit_folded_g<H: Digest32>(
    hash: H,
    dom: &mut BlockDomainF5,
    q1: &[G],
    salt_seed: &[u8; 32],
) -> Result<PrunedArityTree, Error> {
    let mut top_leaves = filled(TOP_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let n = dom.len; // 4096 fibres -> 1024 folded leaves = 1 subtree!
    let q1_lo: Vec<F> = q1.iter().map(|v| v.lo).collect();
    let q1_hi: Vec<F> = q1.iter().map(|v| v.hi).collect();
    let mut word_lo = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut word_hi = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut sub_buf = filled(SUBTREE_LEAVES, [0u8; 32]).map_err(|_| Error::Allocation)?;
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    let zero_buf = [0u8; FOLDED_LEAF_BYTES];
    for start in (0..FIBRE_COUNT).step_by(n) {
        dom.fill_block(start);
        dom.eval_256_f(&q1_lo, &mut word_lo, &mut scratch_f);
        dom.eval_256_f(&q1_hi, &mut word_hi, &mut scratch_f);
        let block_folded = n / 4;
        for sub in 0..(block_folded / SUBTREE_LEAVES) {
            let sub_local = sub * SUBTREE_LEAVES;
            let leaf_base = (start / 4) + sub_local;
            for k in 0..SUBTREE_LEAVES {
                let local_u = sub_local + k;
                let u = leaf_base + k;
                for s in 0..4 {
                    buf[40 * s..40 * s + 20].copy_from_slice(&word_lo[4 * local_u + s].to_le_bytes());
                    buf[40 * s + 20..40 * s + 40].copy_from_slice(&word_hi[4 * local_u + s].to_le_bytes());
                }
                let salt = salt_at(hash, salt_seed, u);
                sub_buf[k] = private_leaf_hash_with_digest(hash, 0x72, &buf, &salt);
            }
            top_leaves[leaf_base >> SUBTREE_BITS] = reduce_subtree_root(hash, &mut sub_buf);
        }
    }
    drop(word_lo);
    drop(word_hi);
    drop(scratch_f);"""
    assert old_cf in text, "commit_folded_f5 not found"
    text = text.replace(old_cf, new_cf, 1)

    # 5. subtree_folded_leaves -> G
    old_sf = """fn subtree_folded_leaves<H: Digest32>(
    hash: H,
    dom4: &mut BlockDomainF5,
    q1: &[F],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    let leaf_base = (sid as usize) << SUBTREE_BITS;
    let mut leaves = Vec::with_capacity(SUBTREE_LEAVES);
    if leaf_base >= (1usize << 22) {
        let zero_buf = [0u8; FOLDED_LEAF_BYTES];
        for k in 0..SUBTREE_LEAVES {
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            leaves.push(private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt));
        }
        return Ok(leaves);
    }
    let start = leaf_base * 4;
    let n = dom4.len; // 4096 = 4 * SUBTREE_LEAVES
    dom4.fill_block(start);
    let mut word = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    dom4.eval_256_f(q1, &mut word, &mut scratch_f);
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    for k in 0..SUBTREE_LEAVES {
        for s in 0..4 {
            buf[20 * s..20 * (s + 1)].copy_from_slice(&word[4 * k + s].to_le_bytes());
        }
        let salt = salt_at(hash, salt_seed, leaf_base + k);
        leaves.push(private_leaf_hash_with_digest(hash, 0x72, &buf, &salt));
    }
    Ok(leaves)
}"""
    new_sf = """fn subtree_folded_leaves_g<H: Digest32>(
    hash: H,
    dom4: &mut BlockDomainF5,
    q1: &[G],
    salt_seed: &[u8; 32],
    sid: u32,
) -> Result<Vec<[u8; 32]>, Error> {
    let leaf_base = (sid as usize) << SUBTREE_BITS;
    let mut leaves = Vec::with_capacity(SUBTREE_LEAVES);
    if leaf_base >= (1usize << 22) {
        let zero_buf = [0u8; FOLDED_LEAF_BYTES];
        for k in 0..SUBTREE_LEAVES {
            let salt = salt_at(hash, salt_seed, leaf_base + k);
            leaves.push(private_leaf_hash_with_digest(hash, 0x72, &zero_buf, &salt));
        }
        return Ok(leaves);
    }
    let start = leaf_base * 4;
    let n = dom4.len; // 4096 = 4 * SUBTREE_LEAVES
    dom4.fill_block(start);
    let q1_lo: Vec<F> = q1.iter().map(|v| v.lo).collect();
    let q1_hi: Vec<F> = q1.iter().map(|v| v.hi).collect();
    let mut word_lo = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut word_hi = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    let mut scratch_f = filled(n, F::ZERO).map_err(|_| Error::Allocation)?;
    dom4.eval_256_f(&q1_lo, &mut word_lo, &mut scratch_f);
    dom4.eval_256_f(&q1_hi, &mut word_hi, &mut scratch_f);
    let mut buf = [0u8; FOLDED_LEAF_BYTES];
    for k in 0..SUBTREE_LEAVES {
        for s in 0..4 {
            buf[40 * s..40 * s + 20].copy_from_slice(&word_lo[4 * k + s].to_le_bytes());
            buf[40 * s + 20..40 * s + 40].copy_from_slice(&word_hi[4 * k + s].to_le_bytes());
        }
        let salt = salt_at(hash, salt_seed, leaf_base + k);
        leaves.push(private_leaf_hash_with_digest(hash, 0x72, &buf, &salt));
    }
    Ok(leaves)
}"""
    assert old_sf in text, "subtree_folded_leaves not found"
    text = text.replace(old_sf, new_sf, 1)

    # 6. Simultaneous 3-point OOD + G-aff opening + rank guard + assembly in prove_f5w24_attempt
    old_ood_open = """    let rec27 = encode_record_f5(27, &payload25)?;
    let (z0, state1) = sample_ood_f_one(state, 27, &rec27, hash).ok_or(Error::Rejected)?;
    sem_bytes.extend_from_slice(&rec27);

    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {
        let mut basis = [F::ONE; 512];
        let mut width = 1usize;
        let mut factor = pt.x;
        while width < 512 {
            for j in 0..width {
                basis[width + j] = basis[j].mul(factor);
            }
            width *= 2;
            let sq = factor.mul(factor);
            factor = sq.add(sq).sub(F::ONE);
        }
        core::array::from_fn(|l| {
            let mut p0 = F::ZERO;
            let mut p1 = F::ZERO;
            if l < 27 {
                let col = &base_coeffs[l];
                for k in 0..512 {
                    p0 = p0.add(basis[k].mul_m31(col[2 * k]));
                    p1 = p1.add(basis[k].mul_m31(col[2 * k + 1]));
                }
            } else {
                let col: &[F; 1024] = if l == 27 {
                    &h1_coeffs
                } else if l == 28 {
                    &h2_coeffs
                } else {
                    &d_coeffs
                };
                for k in 0..512 {
                    p0 = p0.add(col[2 * k].mul(basis[k]));
                    p1 = p1.add(col[2 * k + 1].mul(basis[k]));
                }
            }
            p0.add(pt.y.mul(p1))
        })
    };
    let ep0 = eval_at_ood(z0);
    let rec28 = encode_record_f5(28, &encode_f_slice(&ep0))?;
    let (z1, state2) = sample_ood_f_one(state1, 28, &rec28, hash).ok_or(Error::Rejected)?;
    if z0 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec28);

    let ep1 = eval_at_ood(z1);
    let rec29 = encode_record_f5(29, &encode_f_slice(&ep1))?;
    let (z2, state3) = sample_ood_f_one(state2, 29, &rec29, hash).ok_or(Error::Rejected)?;
    if z2 == z0 || z2 == z1 {
        return Err(Error::Rejected);
    }
    sem_bytes.extend_from_slice(&rec29);
    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);

    let y2 = eval_at_ood(z2);
    let y1_bytes = encode_f_slice(&y2);

    let mut t = TranscriptF5::new(hash, state3, Variant::S2);
    let gamma = t.scalar_f(30, &y1_bytes, true);
    let gp = powers_f::<COLS>(gamma);

    let mut q = vec![F::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = F::from_m31(base_coeffs[0][j]);
        for l in 1..27 {
            acc = acc.add(gp[l].mul_m31(base_coeffs[l][j]));
        }
        acc = acc.add(gp[27].mul(h1_coeffs[j]));
        acc = acc.add(gp[28].mul(h2_coeffs[j]));
        acc = acc.add(gp[29].mul(d_coeffs[j]));
        q[j] = acc;
    }

    let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2])?;
    let mut inactive = F::ZERO;
    for j in 0..1024 {
        let w0 = w.raw(0, j);
        if w0 != F::ZERO {
            inactive = inactive.add(q[j]);
        }
    }
    debug_assert_eq!(inactive, F::ZERO, "all 27 base columns, H1, H2, and D must be inactive-balanced");
    let inactive_bytes = inactive.to_le_bytes();
    let kappa = t.scalar_f(31, &inactive_bytes, false);
    let weights = w.materialize(kappa);
    let c0 = round_poly_f5(&q, &weights);
    let c0_bytes = encode_f_slice(&[c0[0], c0[1], c0[2], c0[3], c0[5], c0[6]]);
    let alpha0 = t.scalar_f(32, &c0_bytes, false);
    let q1 = fold_f5(&q, alpha0, false);
    let w1 = fold_f5(&weights, alpha0, true);

    let folded_tree = commit_folded_f5(hash, dom4, &q1, &folded_salt_seed)?;
    let folded_root = folded_tree.root();
    drop(q);
    let c1 = round_poly_f5(&q1, &w1);
    drop(w1);
    let c1_bytes = encode_f_slice(&[c1[0], c1[1], c1[2], c1[3], c1[5], c1[6]]);
    let mut payload33 = Vec::with_capacity(32 + c1_bytes.len());
    payload33.extend_from_slice(&folded_root);
    payload33.extend_from_slice(&c1_bytes);
    let alpha1 = t.scalar_f(33, &payload33, false);

    let final_message = fold_f5(&q1, alpha1, false);
    let final_bytes = encode_f_slice(&final_message);
    let queries = t.queries(34, &final_bytes)?;
    let _rho = t.scalar_f(35, &[], false);

    // Active F-linear rank guard on (H1, H2, D) AND per-column M31 trace_guard on all 27 base columns!
    let rank_triple = ranks_joint_f5(&w, &weights, gamma, [alpha0, alpha1], &queries);
    if !hiding_rank_f5(rank_triple) {
        return Err(Error::Rejected);
    }
    let _base_trace_ranks = trace_guard_w24(&w, &queries, 3)?;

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
        let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs);
        prefix.extend_from_slice(&c1_leaf);
        prefix.extend_from_slice(&c2_leaf);
        prefix.extend_from_slice(&salt_at(hash, &c1_salt_seed, u.get()));
        prefix.extend_from_slice(&salt_at(hash, &c2_salt_seed, u.get()));
        let f_idx = u.get() / 4;
        for s in 0..4 {
            let v = eval_q1_at(&q1, 4 * f_idx + s);
            prefix.extend_from_slice(&v.to_le_bytes());
        }
        prefix.extend_from_slice(&salt_at(hash, &folded_salt_seed, f_idx));
    }

    let c_indices = distinct_sorted(&queries, false);
    let f_indices = distinct_sorted(&queries, true);
    let mp_c1 = c1_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c1_leaves(hash, dom1, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c1_tree);
    let mp_c2 = c2_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c2_leaves(hash, dom1, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c2_tree);
    let mp_f = folded_tree
        .multiproof_recomputed(hash, &f_indices, |sid| {
            subtree_folded_leaves(hash, dom4, &q1, &folded_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;"""

    new_ood_open = """    let rec27 = encode_record_f5(27, &payload25)?;
    let ([z0, z1, z2], state3) = sample_ood_f_simul(state, &rec27, hash).ok_or(Error::Rejected)?;
    sem_bytes.extend_from_slice(&rec27);
    debug_assert_eq!(sem_bytes.len(), crate::f5w24_format::SEMANTIC_BYTES);

    let eval_at_ood = |pt: QuinticCirclePoint| -> [F; COLS] {
        let mut basis = [F::ONE; 512];
        let mut width = 1usize;
        let mut factor = pt.x;
        while width < 512 {
            for j in 0..width {
                basis[width + j] = basis[j].mul(factor);
            }
            width *= 2;
            let sq = factor.mul(factor);
            factor = sq.add(sq).sub(F::ONE);
        }
        core::array::from_fn(|l| {
            let mut p0 = F::ZERO;
            let mut p1 = F::ZERO;
            if l < 27 {
                let col = &base_coeffs[l];
                for k in 0..512 {
                    p0 = p0.add(basis[k].mul_m31(col[2 * k]));
                    p1 = p1.add(basis[k].mul_m31(col[2 * k + 1]));
                }
            } else {
                let col: &[F; 1024] = if l == 27 {
                    &h1_coeffs
                } else if l == 28 {
                    &h2_coeffs
                } else {
                    &d_coeffs
                };
                for k in 0..512 {
                    p0 = p0.add(col[2 * k].mul(basis[k]));
                    p1 = p1.add(col[2 * k + 1].mul(basis[k]));
                }
            }
            p0.add(pt.y.mul(p1))
        })
    };
    let ep0 = eval_at_ood(z0);
    let ep1 = eval_at_ood(z1);
    let y2 = eval_at_ood(z2);
    let mut ood_bytes = Vec::with_capacity(crate::f5w24_format::OOD_ENDPOINTS_BYTES);
    ood_bytes.extend_from_slice(&encode_f_slice(&ep0));
    ood_bytes.extend_from_slice(&encode_f_slice(&ep1));
    ood_bytes.extend_from_slice(&encode_f_slice(&y2));

    let mut t = TranscriptF5::new(hash, state3, Variant::S2);
    let gp = t.sample_affine_g(30, &ood_bytes);

    let mut q = vec![G::ZERO; 1024];
    for j in 0..1024 {
        let mut acc = G::from_m31(base_coeffs[0][j]);
        for l in 1..27 {
            acc = acc.add(gp[l].mul_m31(base_coeffs[l][j]));
        }
        acc = acc.add(gp[27].mul_f(h1_coeffs[j]));
        acc = acc.add(gp[28].mul_f(h2_coeffs[j]));
        acc = acc.add(gp[29].mul_f(d_coeffs[j]));
        q[j] = acc;
    }

    let w = PointWeightsF5W24::new(alpha, &[z0, z1, z2])?;
    let mut inactive = G::ZERO;
    for j in 0..1024 {
        let w0 = w.raw(0, j);
        if w0 != F::ZERO {
            inactive = inactive.add(q[j]);
        }
    }
    debug_assert_eq!(inactive, G::ZERO, "all 27 base columns, H1, H2, and D must be inactive-balanced");
    let inactive_bytes = inactive.to_le_bytes();
    let kappa = t.scalar_f(31, &inactive_bytes, false);
    let weights = w.materialize(kappa);
    let c0 = round_poly_gf(&q, &weights);
    let c0_bytes = encode_g_slice(&[c0[0], c0[1], c0[2], c0[3], c0[5], c0[6]]);
    let alpha0 = t.scalar_g(32, &c0_bytes, false);
    let q1 = fold_g(&q, alpha0, false);
    let w1 = fold_f_to_g_dual(&weights, alpha0);

    let folded_tree = commit_folded_g(hash, dom4, &q1, &folded_salt_seed)?;
    let folded_root = folded_tree.root();
    drop(q);
    let c1 = round_poly_gg(&q1, &w1);
    drop(w1);
    let c1_bytes = encode_g_slice(&[c1[0], c1[1], c1[2], c1[3], c1[5], c1[6]]);
    let mut payload33 = Vec::with_capacity(32 + c1_bytes.len());
    payload33.extend_from_slice(&folded_root);
    payload33.extend_from_slice(&c1_bytes);
    let alpha1 = t.scalar_g(33, &payload33, false);

    let final_message = fold_g(&q1, alpha1, false);
    let final_bytes = encode_g_slice(&final_message);
    let queries = t.queries(34, &final_bytes)?;
    let _rho = t.scalar_f(35, &[], false);

    // Active F-linear rank guard on (H1, H2, D) (520 x 3,072) AND per-column M31 trace_guard on all 27 base columns!
    let rank_triple = ranks_joint_g(&w, &weights, [gp[27], gp[28], gp[29]], [alpha0, alpha1], &queries);
    if !hiding_rank_f5(rank_triple) {
        return Err(Error::Rejected);
    }
    let _base_trace_ranks = trace_guard_w24(&w, &queries, 3)?;

    // Assemble header..nodes prefix (OFF_CERTIFICATE bytes), then append certificate & geometry hints.
    let mut prefix = Vec::with_capacity(OFF_CERTIFICATE);
    prefix.extend_from_slice(MAGIC);
    prefix.push(Variant::S2.tag());
    prefix.extend_from_slice(&[0u8; 7]);
    prefix.extend_from_slice(&sem_bytes);
    prefix.extend_from_slice(&ood_bytes);
    prefix.extend_from_slice(&inactive_bytes);
    prefix.extend_from_slice(&c0_bytes);
    prefix.extend_from_slice(&folded_root);
    prefix.extend_from_slice(&c1_bytes);
    prefix.extend_from_slice(&final_bytes);

    for &query in &queries {
        let u = FibreIndex::new(query as usize).map_err(|_| Error::Query)?;
        let (c1_leaf, c2_leaf) = open_fibre_f5(u, &base_coeffs, &h1_coeffs, &h2_coeffs, &d_coeffs);
        prefix.extend_from_slice(&c1_leaf);
        prefix.extend_from_slice(&c2_leaf);
        prefix.extend_from_slice(&salt_at(hash, &c1_salt_seed, u.get()));
        prefix.extend_from_slice(&salt_at(hash, &c2_salt_seed, u.get()));
        let f_idx = u.get() / 4;
        for s in 0..4 {
            let v = eval_q1_at_g(&q1, 4 * f_idx + s);
            prefix.extend_from_slice(&v.to_le_bytes());
        }
        prefix.extend_from_slice(&salt_at(hash, &folded_salt_seed, f_idx));
    }

    let c_indices = distinct_sorted(&queries, false);
    let f_indices = distinct_sorted(&queries, true);
    let mp_c1 = c1_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c1_leaves(hash, dom1, &base_coeffs, &d_coeffs, &c1_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c1_tree);
    let mp_c2 = c2_tree
        .multiproof_recomputed(hash, &c_indices, |sid| {
            subtree_c2_leaves(hash, dom1, &h1_coeffs, &h2_coeffs, &c2_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;
    drop(c2_tree);
    let mp_f = folded_tree
        .multiproof_recomputed(hash, &f_indices, |sid| {
            subtree_folded_leaves_g(hash, dom4, &q1, &folded_salt_seed, sid)
        })
        .ok_or(Error::Merkle)?;"""

    assert old_ood_open in text, "OOD/opening section not found in f5w24_prover.rs"
    text = text.replace(old_ood_open, new_ood_open, 1)
    path.write_text(text)


def main() -> None:
    root = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".")
    core_field = root / "crates/aspis-core/src/field"
    probe_src = root / "crates/aspis-r1-cost-probe/src"

    (core_field / "decic.rs").write_text(DECIC_RS)
    patch_field_rs(root / "crates/aspis-core/src/field.rs")
    (probe_src / "f5w24_format.rs").write_text(F5W24_FORMAT_RS)
    (probe_src / "f5w24_weights.rs").write_text(F5W24_WEIGHTS_RS)
    (probe_src / "f5w24_verify.rs").write_text(F5W24_VERIFY_RS)
    (probe_src / "f5w24_one_tx.rs").write_text(F5W24_ONE_TX_RS)
    (probe_src / "f5w24_rank.rs").write_text(F5W24_RANK_RS)
    patch_prover_rs(probe_src / "f5w24_prover.rs")

    print("Applied bincu_gaff.py cleanly (Binary F5H-A2T + Hybrid G-aff + simul-OOD, PROOF_BYTES=60972).")


if __name__ == "__main__":
    main()
