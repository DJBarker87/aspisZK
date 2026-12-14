#!/usr/bin/env python3
"""Overlay 3 for native quintic F = M31[X]/(X^5 - X - 6): wire format, weights, verifier, one-tx SBF wiring.

Adds `f5_format.rs`, `f5_weights.rs`, `f5_verify.rs`, and `f5_one_tx.rs` to
`crates/aspis-r1-cost-probe/src/`, exports them from `lib.rs`, and switches the
one-transaction program entrypoint in `programs/r1-cost-probe/src/` to `f5_one_tx`.
Leaves all existing E/R1 verifier modules untouched.
"""
from pathlib import Path

F5_FORMAT_RS = r'''//! Wire format and canonicality scan for the native quintic F (28-column, width-16) one-tx proof.

use crate::transport::Variant;
use crate::verifier::Error;

pub const COLS: usize = 28;
pub const BASE_COLS: usize = 26;
pub const EXT_COLS: usize = 2;
pub const F_BYTES: usize = 20;
pub const QUERIES: usize = 17;

pub const MAGIC: &[u8; 8] = b"ASPIS5F5";
pub const DOMAIN_TAG: &[u8] = b"v2-quintic-f5";

// Semantic section: c1_root (32) + 27 headers (135) + c2_root (32) + mask_sum (20)
// + 10 rounds (10 * 560) + row 25 (112 * 20) + row 26 (28 * 20) = 8,619 bytes.
pub const SEMANTIC_PREFIX_BYTES: usize = 32 + 26 * 5 + 32 + 20 + 10 * (28 * F_BYTES) + (4 * COLS * F_BYTES);
pub const ROW26_RECORD_BYTES: usize = 5 + COLS * F_BYTES;
pub const SEMANTIC_BYTES: usize = SEMANTIC_PREFIX_BYTES + ROW26_RECORD_BYTES;

pub const HEADER_BYTES: usize = 16;
pub const Y1_BYTES: usize = COLS * F_BYTES; // 560
pub const INACTIVE_BYTES: usize = F_BYTES; // 20
pub const ROUND_BYTES: usize = 7 * F_BYTES; // 140
pub const FOLDED_ROOT_BYTES: usize = 32;
pub const FINAL_BYTES: usize = 64 * F_BYTES; // 1,280

pub const C1_POINT_BYTES: usize = BASE_COLS * 4 + F_BYTES; // 124
pub const C1_LEAF_BYTES: usize = 4 * C1_POINT_BYTES; // 496
pub const C2_LEAF_BYTES: usize = 4 * F_BYTES; // 80
pub const FOLDED_LEAF_BYTES: usize = 4 * F_BYTES; // 80
pub const OPENING_BYTES: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 32 + 32 + FOLDED_LEAF_BYTES + 32; // 752
pub const OPENINGS_BYTES: usize = QUERIES * OPENING_BYTES; // 12,784

pub const SLOT_NODES: [usize; 3] = [761, 761, 712];
pub const NODES_BYTES: usize = (SLOT_NODES[0] + SLOT_NODES[1] + SLOT_NODES[2]) * 32; // 71,488
pub const CERTIFICATE_BYTES: usize = 6 * 2 * F_BYTES; // 240
pub const GEOMETRY_BYTES: usize = QUERIES * 20; // 340

pub const OFF_HEADER: usize = 0;
pub const OFF_SEMANTIC: usize = OFF_HEADER + HEADER_BYTES; // 16
pub const OFF_Y1: usize = OFF_SEMANTIC + SEMANTIC_BYTES; // 8,635
pub const OFF_INACTIVE: usize = OFF_Y1 + Y1_BYTES; // 9,195
pub const OFF_ROUND0: usize = OFF_INACTIVE + INACTIVE_BYTES; // 9,215
pub const OFF_FOLDED_ROOT: usize = OFF_ROUND0 + ROUND_BYTES; // 9,355
pub const OFF_ROUND1: usize = OFF_FOLDED_ROOT + FOLDED_ROOT_BYTES; // 9,387
pub const OFF_FINAL: usize = OFF_ROUND1 + ROUND_BYTES; // 9,527
pub const OFF_OPENINGS: usize = OFF_FINAL + FINAL_BYTES; // 10,807
pub const OFF_NODES: usize = OFF_OPENINGS + OPENINGS_BYTES; // 23,591
pub const OFF_CERTIFICATE: usize = OFF_NODES + NODES_BYTES; // 95,079
pub const OFF_GEOMETRY: usize = OFF_CERTIFICATE + CERTIFICATE_BYTES; // 95,319
pub const PROOF_BYTES: usize = OFF_GEOMETRY + GEOMETRY_BYTES; // 95,659

const _: () = assert!(SEMANTIC_PREFIX_BYTES == 8_054);
const _: () = assert!(SEMANTIC_BYTES == 8_619);
const _: () = assert!(OPENING_BYTES == 752);
const _: () = assert!(PROOF_BYTES == 95_659);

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
        0 | 1 | 3..=13 => Some((0, 0)),
        2 => Some((1, 32)),
        14 => Some((2, F_BYTES)),
        15..=24 => Some((2, 28 * F_BYTES)),
        25 => Some((3, 4 * COLS * F_BYTES)),
        26 => Some((4, COLS * F_BYTES)),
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

/// Canonical M31 word scan over y1, inactive, round0, round1, final_message and all 17 query leaves.
/// (Semantic rows 14..=26, certificate, and geometry hints are canonically checked during decode.)
#[inline(never)]
pub fn canonical_scan_f5(proof: &[u8]) -> Result<(), Error> {
    if !scan_words_canonical(&proof[OFF_Y1..OFF_FOLDED_ROOT])
        || !scan_words_canonical(&proof[OFF_ROUND1..OFF_OPENINGS])
    {
        return Err(Error::Parse);
    }
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        if !scan_words_canonical(&q[..C1_LEAF_BYTES + C2_LEAF_BYTES])
            || !scan_words_canonical(&q[C1_LEAF_BYTES + C2_LEAF_BYTES + 64..C1_LEAF_BYTES + C2_LEAF_BYTES + 64 + FOLDED_LEAF_BYTES])
        {
            return Err(Error::Parse);
        }
    }
    Ok(())
}
'''

F5_WEIGHTS_RS = r'''//! Final opening weights in native quintic F = M31[X]/(X^5 - X - 6).
//!
//! Uses `crate::transport::TAU` (`[3, 4, 2, 0, 1]`), `crate::weights::{QUARTER, PERM}`,
//! heap-allocated F-valued OOD circle factors, and single-column F masking (no split-K extra term).

use alloc::vec::Vec;
use aspis_core::field::quintic::{double_x_f, Quintic as F, QuinticCirclePoint};
use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};
use crate::transport::{Variant, TAU};
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub const S2_INACTIVE_GROUPS: [u8; 64] = [
    0, 1, 2, 3, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 4, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7,
    4, 7, 7, 7, 7, 4, 5, 5, 5, 4, 5, 5, 5, 8, 9, 10, 8, 11, 2, 2, 10, 4, 5, 5, 6, 4, 5, 5, 6, 7,
    7, 7, 7,
];
pub const S2_INACTIVE_MASKS: [u16; 12] = [
    32769, 49217, 49280, 16448, 32767, 16383, 49151, 65535, 49152, 57344, 49216, 33024,
];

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

#[inline(never)]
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
    sum.mul_m31(QUARTER.mul(QUARTER))
}

#[inline(always)]
pub fn kappa_sum_f(kappa: F, parts: &[F; 7]) -> F {
    let mut sum = parts[6];
    let mut kind = 6;
    while kind > 0 {
        kind -= 1;
        sum = sum.mul_add(kappa, parts[kind]);
    }
    sum
}

pub struct PointWeightsF5 {
    wide_factors: Vec<F>,
    points: [[F; 10]; 3],
}

impl PointWeightsF5 {
    #[inline(never)]
    pub fn new(alpha: [F; 10], z: &[QuinticCirclePoint; 2]) -> Result<Self, Error> {
        let mut wide_factors = aspis_core::r0::heap::filled(40, F::ZERO).map_err(|_| Error::Allocation)?;
        let mut k = 0;
        while k < 2 {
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
            5 | 6 => {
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

    pub fn dual_raw(&self, kind: usize, j: usize, fold: &[F; 2]) -> F {
        let a = powers_f::<4>(fold[0]);
        let b = powers_f::<4>(fold[1]);
        let mut sum = F::ZERO;
        let mut s = 0;
        while s < 16 {
            sum = sum.add(a[PERM[s % 4]].mul(b[PERM[s / 4]]).mul(self.raw(kind, 16 * j + s)));
            s += 1;
        }
        sum.mul_m31(QUARTER.mul(QUARTER))
    }

    pub fn materialize(&self, kappa: F) -> Vec<F> {
        let mut out = Vec::with_capacity(1024);
        for j in 0..1024 {
            let parts: [F; 7] = core::array::from_fn(|k| self.raw(k, j));
            out.push(kappa_sum_f(kappa, &parts));
        }
        out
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
        let mut parts = [F::ZERO; 7];
        parts[0] = inactive_tensor_f(&a, &b, &inactive_groups_f(eq));
        parts[4] = point_mask_weight_f(&a, &b, &self.points[0], eq);
        let mut k = 0;
        while k < 2 {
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
        kappa_sum_f(kappa, &parts)
    }
}
'''

F5_VERIFY_RS = r'''//! Native quintic F semantic transcript, counter-redraw OOD sampler, and PreparedF5.

use alloc::boxed::Box;
use alloc::vec::Vec;
use aspis_core::field::quintic::{
    circle_point_from_param_f, fold_m31, gamma_sample_f, ordinary_sample_f, red1, red_u64,
    DenseDot, Quintic as F, QuinticCirclePoint, P_U32,
};
use aspis_core::Digest32;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::f5_format::{
    parse_record_f5, row_shape_f5, COLS, DOMAIN_TAG, F_BYTES, OFF_FOLDED_ROOT, OFF_FINAL,
    OFF_INACTIVE, OFF_ROUND0, OFF_SEMANTIC, OFF_Y1, SEMANTIC_PREFIX_BYTES,
};
use crate::f5_weights::{field_f, kappa_sum_f, powers_f};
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
        let domain: &[u8] = b"UNPROVED:V2:F5:PRIVATE-SALTED:P3";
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

    pub fn queries(&mut self, row: u8, payload: &[u8]) -> Result<[u32; 17], Error> {
        let mut inner = crate::transcript::Transcript::resume(self.hash, self.state);
        let q = inner.queries(row, payload)?;
        self.state = inner.state;
        Ok(q)
    }
}

/// Deterministic counter-redraw OOD circle sampler over F \ M31 (no fallback point).
#[inline(never)]
pub fn sample_ood_f_one<H: Digest32>(
    state: [u8; 32],
    row: u8,
    framed: &[u8],
    hash: H,
) -> Option<(QuinticCirclePoint, [u8; 32])> {
    let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], framed]);
    let mut counter = 0u8;
    while counter < OOD_MAX_ATTEMPTS {
        let block = hash.digest(&[&absorbed, &[1, counter]]);
        let t = ordinary_sample_f(&block);
        if let Some(pt) = circle_point_from_param_f(t) {
            let next = hash.digest(&[&absorbed, &[2, counter]]);
            return Some((pt, next));
        }
        counter += 1;
    }
    None
}

#[inline(never)]
pub fn sample_ood_f_pair<H: Digest32>(
    state: [u8; 32],
    r25: &[u8],
    r26: &[u8],
    hash: H,
) -> Option<([QuinticCirclePoint; 2], [u8; 32])> {
    let (z0, state1) = sample_ood_f_one(state, 25, r25, hash)?;
    let (z1, state2) = sample_ood_f_one(state1, 26, r26, hash)?;
    if z0 == z1 {
        return None;
    }
    Some(([z0, z1], state2))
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
    let mut p = [[0u64; 5]; 28];
    let mut sums = [0u64; 5];
    let mut bad = 0u32;
    for (i, b) in bytes.chunks_exact(20).enumerate() {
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
        p[i] = [l0 as u64, l1 as u64, l2 as u64, l3 as u64, l4 as u64];
        sums[0] += p[i][0];
        sums[1] += p[i][1];
        sums[2] += p[i][2];
        sums[3] += p[i][3];
        sums[4] += p[i][4];
    }
    if bad & 0x8000_0000 != 0 {
        return Err(Error::Semantic);
    }
    let mut k = 0;
    while k < 5 {
        if red_u64(sums[k] + p[0][k]) != running.0[k] {
            return Err(Error::Semantic);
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
    public: Public<'_>,
    sem_prefix: &[u8],
    hash: H,
) -> Result<([F; 10], Vec<F>, [u8; 32]), Error> {
    if sem_prefix.len() != SEMANTIC_PREFIX_BYTES {
        return Err(Error::Semantic);
    }
    let public_bytes = public.public_bytes().map_err(|_| Error::Semantic)?;
    let root = &sem_prefix[..32];
    let mut state = hash.digest(&[
        r1_wire::DOMAIN,
        DOMAIN_TAG,
        &[0],
        &(public_bytes.len() as u32).to_le_bytes(),
        &public_bytes,
        root,
    ]);
    let mut wide = [F::ZERO; 15];
    let mut alpha = [F::ZERO; 10];
    let mut running = F::ZERO;
    let mut at = 32usize;
    for row in 0..15u8 {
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
            0..=1 => wide[13 + row as usize] = sample,
            2 => wide[12] = sample,
            _ => {
                wide[(row - 3) as usize] = sample;
                if row == 14 {
                    running = F::from_le_bytes(payload).ok_or(Error::Semantic)?;
                }
            }
        }
    }
    for row in 15..25u8 {
        let end = at + 5 + 28 * F_BYTES;
        let record = sem_prefix.get(at..end).ok_or(Error::Semantic)?;
        let payload = parse_record_f5(row, record)?;
        let absorbed = hash.digest(&[&state, &[0, 0xa0 + row], record]);
        let block = hash.digest(&[&absorbed, &[1]]);
        let x = ordinary_sample_f(&block);
        state = hash.digest(&[&absorbed, &[2]]);
        at = end;
        let i = (row - 15) as usize;
        alpha[i] = x;
        running = wide_round_f5(payload, running, x)?;
    }
    let tail = &sem_prefix[at..];
    let payload25 = parse_record_f5(25, tail)?;
    let values = decode_f_slice(payload25, 4 * COLS)?;
    let claims: &[[F; COLS]; 3] = values[..3 * COLS]
        .as_chunks::<COLS>()
        .0
        .try_into()
        .map_err(|_| Error::Semantic)?;
    let terminal = public
        .terminal_f5(claims, &alpha, &wide)
        .map_err(|_| Error::Semantic)?;
    // Single F mask column D is lane 27 -> index 3*28 + 27 = 111.
    let mask = values[3 * COLS + 27];
    if running != mask.add(wide[11].mul(terminal)) {
        return Err(Error::Semantic);
    }
    Ok((alpha, values, state))
}

pub struct PreparedF5 {
    pub roots: [[u8; 32]; 2],
    pub gamma: F,
    pub kappa: F,
    pub alpha: [F; 2],
    pub rho: F,
    pub queries: [u32; 17],
    pub point_alpha: Box<[F; 10]>,
    pub z: [QuinticCirclePoint; 2],
    pub claim: F,
    pub state: [u8; 32],
}

#[inline(never)]
fn batch_parts_and_horner_f5(
    g: &[F; COLS],
    values: &[F],
    endpoint: &[F],
    y1_bytes: &[u8],
    inactive: F,
    kappa: F,
) -> F {
    let mut parts = [F::ZERO; 7];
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
            dot.push(g[j], endpoint[j]);
        }
        parts[5] = endpoint[0].add(dot.finish());
    }
    {
        let mut dot = DenseDot::new();
        for j in 1..COLS {
            dot.push(g[j], field_f(y1_bytes, j));
        }
        parts[6] = field_f(y1_bytes, 0).add(dot.finish());
    }
    kappa_sum_f(kappa, &parts)
}

impl PreparedF5 {
    #[inline(never)]
    pub fn from_proof<H: Digest32>(
        public: Public<'_>,
        proof: &[u8],
        hash: H,
        g: &mut [F; COLS],
    ) -> Result<Box<Self>, Error> {
        let sem_prefix = &proof[OFF_SEMANTIC..OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES];
        let r26 = &proof[OFF_SEMANTIC + SEMANTIC_PREFIX_BYTES..OFF_Y1];
        let (point, values, state) = read_state_f5(public, sem_prefix, hash)?;
        let r25_len = 5 + 4 * COLS * F_BYTES;
        let r25 = &sem_prefix[SEMANTIC_PREFIX_BYTES - r25_len..];
        let endpoint_bytes = parse_record_f5(26, r26)?;
        let endpoint = decode_f_slice(endpoint_bytes, COLS)?;
        let (z, state) = sample_ood_f_pair(state, r25, r26, hash).ok_or(Error::Semantic)?;

        // c1_root at sem_prefix[0..32]; row 0 (5 B) + row 1 (5 B) + row 2 header (5 B) -> c2_root at [47..79].
        let roots = [
            sem_prefix[..32].try_into().unwrap(),
            sem_prefix[47..79].try_into().unwrap(),
        ];

        let y1_bytes = &proof[OFF_Y1..OFF_INACTIVE];
        let inactive = F::from_le_bytes(&proof[OFF_INACTIVE..OFF_ROUND0]).ok_or(Error::Parse)?;
        let round0 = &proof[OFF_ROUND0..OFF_FOLDED_ROOT];
        let folded_and_r1 = &proof[OFF_FOLDED_ROOT..OFF_FINAL];
        let final_message = &proof[OFF_FINAL..crate::f5_format::OFF_OPENINGS];

        let mut t = TranscriptF5::new(hash, state, Variant::S2);
        let gamma = t.scalar_f(27, y1_bytes, true);
        let kappa = t.scalar_f(28, &proof[OFF_INACTIVE..OFF_ROUND0], false);
        let alpha0 = t.scalar_f(29, round0, false);
        let alpha1 = t.scalar_f(30, folded_and_r1, false);
        let queries = t.queries(31, final_message)?;
        let rho = t.scalar_f(32, &[], false);

        *g = powers_f::<COLS>(gamma);
        let claim = batch_parts_and_horner_f5(g, &values, &endpoint, y1_bytes, inactive, kappa);
        Ok(Box::new(Self {
            roots,
            gamma,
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

F5_ONE_TX_RS = r'''//! Integrated native quintic F one-transaction Circle STARK verifier (and prover packer).

use alloc::vec::Vec;
use aspis_core::field::quintic::{
    fold_m31, red_u64, DenseDot, Quintic as F, P_U64,
};
use aspis_core::field::M31;
use aspis_core::r0::{domain, merkle};
use aspis_core::state_only_private_merkle::private_leaf_hash_with_digest;
use aspis_core::Digest32;
use aspis_statement::pool_v1::pair_forest_semantic_terminal::r0::Public;
use crate::f5_format::{
    canonical_scan_f5, parse_shape_f5, slot_offset, BASE_COLS, C1_LEAF_BYTES, C1_POINT_BYTES,
    C2_LEAF_BYTES, CERTIFICATE_BYTES, COLS, FOLDED_LEAF_BYTES, GEOMETRY_BYTES, OFF_CERTIFICATE,
    OFF_FINAL, OFF_FOLDED_ROOT, OFF_GEOMETRY, OFF_NODES, OFF_OPENINGS, OFF_ROUND0, OFF_ROUND1,
    OPENING_BYTES, QUERIES,
};
use crate::f5_verify::{PreparedF5, TranscriptF5};
use crate::f5_weights::{field_f, powers_f, PointWeightsF5};
use crate::multiproof;
use crate::verifier::{Error, Observer};
use crate::weights::QUARTER;

pub mod format {
    pub use crate::f5_format::{MAGIC, PROOF_BYTES, SLOT_NODES};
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

/// First-fold column aggregation in F for 26 base M31 columns + 2 F columns (H at 26, D at 27).
/// C1 stores 26 base M31 lanes + 5 limbs of D (stride 124 B/point);
/// C2 stores 5 limbs of H (stride 20 B/point).
#[inline(never)]
pub fn joint_base_f5(
    openings: &[u8],
    g: &[F; COLS],
    circle: &[[F; 4]],
) -> Result<[F; 4], Error> {
    const LANES: usize = BASE_COLS + 10; // 36 M31 lanes: 0..26 base, 26..31 D, 31..36 H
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
                (C1_LEAF_BYTES + 4 * (lane - (BASE_COLS + 5)), 20)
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
    let mut dots: [DenseDot; 4] = core::array::from_fn(|_| DenseDot::new());
    for j in 0..BASE_COLS {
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
    // Lanes 26..31 in acc are D (column 27); lanes 31..36 in acc are H (column 26).
    for (col_idx, base_lane) in [(27usize, BASE_COLS), (26usize, BASE_COLS + 5)] {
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
            dots[k].push(g[col_idx], val);
        }
    }
    Ok(dots.map(|d| d.finish()))
}

#[inline(always)]
fn cubic_f(alpha: F, h: [F; 4]) -> F {
    h[3].mul_add(alpha, h[2]).mul_add(alpha, h[1]).mul_add(alpha, h[0])
}

#[inline(never)]
pub fn line_sums_and_cubic_f5(
    openings: &[u8],
    queries: &[u32; QUERIES],
    geo: &QueryGeometryF5,
    w: &[F; QUERIES],
    line: &[[F; 2]],
    alpha: [F; 2],
    merged: [F; 4],
) -> (F, F, F) {
    let lhs1 = cubic_f(alpha[0], merged);
    let mut dots: [DenseDot; 5] = core::array::from_fn(|_| DenseDot::new());
    const FOLDED_OFF: usize = C1_LEAF_BYTES + C2_LEAF_BYTES + 64;
    for i in 0..QUERIES {
        let q = &openings[i * OPENING_BYTES + FOLDED_OFF..i * OPENING_BYTES + FOLDED_OFF + FOLDED_LEAF_BYTES];
        let v: [F; 4] = core::array::from_fn(|s| field_f(q, s));
        let [_, _, lx, ly, _] = geo.inverses[i];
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

#[inline(never)]
fn finish_relation_round_f5(round_bytes: &[u8], alpha: F, claim: F) -> Result<F, Error> {
    let c: [F; 7] = core::array::from_fn(|i| field_f(round_bytes, i));
    if c[0].add(c[4]) != claim.mul_m31(QUARTER) {
        return Err(Error::Relation);
    }
    let mut acc = c[6];
    let mut i = 6;
    while i > 0 {
        i -= 1;
        acc = acc.mul_add(alpha, c[i]);
    }
    Ok(acc)
}

#[inline(never)]
fn final_rounds_f5<H: Digest32>(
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
        r[b] = t.scalar_f(ROW_ROUND + b as u8, bytes, false);
        let c1 = current.sub(c0).sub(c0).sub(c2);
        current = c2.mul_add(r[b], c1).mul_add(r[b], c0);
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
fn final_message_at_f5(final_message: &[u8], eq: &[F; 64]) -> F {
    let mut dot = DenseDot::new();
    for j in 0..64 {
        dot.push(field_f(final_message, j), eq[j]);
    }
    dot.finish()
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

fn claims_bytes_f5(claim: F, rhs2: F) -> [u8; 40] {
    let mut out = [0u8; 40];
    out[..20].copy_from_slice(&claim.to_le_bytes());
    out[20..40].copy_from_slice(&rhs2.to_le_bytes());
    out
}

#[inline(never)]
fn final_sumcheck_checks_f5<H: Digest32>(
    p: &PreparedF5,
    final_message: &[u8],
    claim: F,
    rhs2: F,
    geo: &QueryGeometryF5,
    certificate: &[u8],
    hash: H,
    powers: &[F; QUERIES],
) -> Result<(), Error> {
    let mut t = TranscriptF5::resume(hash, p.state);
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_f5(claim, rhs2), false);
    let (current, r) = final_rounds_f5(&mut t, certificate, claim.add(rhs2.mul(lambda)))?;
    let (eq_buf, digits) = equality_tables_f5(&r)?;
    let eq: &[F; 64] = eq_buf.as_slice().try_into().map_err(|_| Error::Allocation)?;
    let f_at = final_message_at_f5(final_message, eq);
    let weights = PointWeightsF5::new(*p.point_alpha, &p.z)?;
    let w_at = weights.at_table(p.alpha, p.kappa, r, eq, &digits);
    let q_at = query_weight_mle_pairs_f5(geo, &r, &digits, powers);
    let combined = w_at.add(q_at.mul(lambda));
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
fn oct_parents_f5<H: Digest32>(
    hash: H,
    root: &[u8; 32],
    ix: &mut [u32; QUERIES],
    val: &mut [[u8; 32]; QUERIES],
    mut n: usize,
    nodes: &[u8],
) -> Result<(), Error> {
    let mut at = 0usize;
    let prefix8: [u8; 2] = [0x52, 8];
    let mut tmp = [0u8; 32];
    for _level in 0..8 {
        let mut i = 0usize;
        let mut w = 0usize;
        while i < n {
            let parent = ix[i] >> 3;
            if i + 1 == n || ix[i + 1] >> 3 != parent {
                let sib = nodes.get(at..at + 224).ok_or(Error::Parse)?;
                let slot = (ix[i] as usize) & 7;
                if slot == 0 {
                    hash.digest_into(&[&prefix8, &val[i], sib], &mut tmp);
                } else if slot == 7 {
                    hash.digest_into(&[&prefix8, sib, &val[i]], &mut tmp);
                } else {
                    let cut = slot * 32;
                    hash.digest_into(&[&prefix8, &sib[..cut], &val[i], &sib[cut..]], &mut tmp);
                }
                val[w] = tmp;
                at += 224;
                ix[w] = parent;
                w += 1;
                i += 1;
                continue;
            }
            let mut slices: [&[u8]; 10] = [&[]; 10];
            slices[0] = &prefix8;
            let mut k = 1usize;
            let mut next = 0usize;
            while i < n && ix[i] >> 3 == parent {
                let slot = (ix[i] as usize) & 7;
                if slot > next {
                    let end = at + 32 * (slot - next);
                    slices[k] = nodes.get(at..end).ok_or(Error::Parse)?;
                    k += 1;
                    at = end;
                }
                slices[k] = &val[i];
                k += 1;
                next = slot + 1;
                i += 1;
            }
            if next < 8 {
                let end = at + 32 * (8 - next);
                slices[k] = nodes.get(at..end).ok_or(Error::Parse)?;
                k += 1;
                at = end;
            }
            hash.digest_into(&slices[..k], &mut tmp);
            val[w] = tmp;
            ix[w] = parent;
            w += 1;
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
    oct_parents_f5(hash, root, &mut idx, &mut val, d, nodes)
}

#[inline(never)]
fn merged_merkle_f5<H: Digest32>(
    proof: &[u8],
    p: &PreparedF5,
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
    public: Public<'_>,
    proof: &[u8],
    hash: H,
) -> Result<(), Error> {
    parse_shape_f5(proof)?;
    canonical_scan_f5(proof)?;
    let mut g = [F::ZERO; COLS];
    let p = PreparedF5::from_proof(public, proof, hash, &mut g)?;
    let geo = checked_geometry_f5(&p.queries, &proof[OFF_GEOMETRY..])?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &proof[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_f5(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_f5(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_f5(&proof[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_f5(&proof[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;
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
    public: Public<'_>,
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
    public: Public<'_>,
    prefix_with_nodes: &[u8],
    hash: H,
) -> Result<Vec<u8>, Error> {
    // Prefix has OFF_CERTIFICATE bytes (header..nodes). Build full 95,659-byte proof.
    if prefix_with_nodes.len() != OFF_CERTIFICATE {
        return Err(Error::Parse);
    }
    let mut g = [F::ZERO; COLS];
    // Temporarily pad with zeros for PreparedF5::from_proof (which only reads up to OFF_OPENINGS).
    let mut buf = Vec::with_capacity(crate::f5_format::PROOF_BYTES);
    buf.extend_from_slice(prefix_with_nodes);
    buf.resize(crate::f5_format::PROOF_BYTES, 0);
    let p = PreparedF5::from_proof(public, &buf, hash, &mut g)?;
    let hints = compute_geometry_hints_f5(&p.queries)?;
    let geo = checked_geometry_f5(&p.queries, &hints)?;
    let w = powers_f::<QUERIES>(p.rho);
    let openings = &buf[OFF_OPENINGS..OFF_NODES];
    let proj = projected_f5(&w, &geo)?;
    let merged = joint_base_f5(openings, &g, &proj.circle)?;
    let (lhs1, rhs1, rhs2) =
        line_sums_and_cubic_f5(openings, &p.queries, &geo, &w, &proj.line, p.alpha, merged);
    if lhs1 != rhs1 {
        return Err(Error::Query);
    }
    let claim0 = finish_relation_round_f5(&buf[OFF_ROUND0..OFF_FOLDED_ROOT], p.alpha[0], p.claim)?;
    let claim1 = finish_relation_round_f5(&buf[OFF_ROUND1..OFF_FINAL], p.alpha[1], claim0)?;

    let weights = PointWeightsF5::new(*p.point_alpha, &p.z)?;
    let kp = powers_f::<7>(p.kappa);
    let final_msg = &buf[OFF_FINAL..OFF_OPENINGS];
    let mut f: Vec<F> = (0..64).map(|j| field_f(final_msg, j)).collect();
    let relation: Vec<F> = (0..64)
        .map(|j| {
            let mut acc = F::ZERO;
            for k in 0..7 {
                acc = acc.add(kp[k].mul(weights.dual_raw(k, j, &p.alpha)));
            }
            acc
        })
        .collect();
    // Query weight vector w_j = sum_i rho^i * basis_j(line_z_i)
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
    let lambda = t.scalar_f(ROW_CLAIMS, &claims_bytes_f5(claim1, rhs2), false);
    let mut u: Vec<F> = (0..64)
        .map(|j| relation[j].add(lambda.mul(query[j])))
        .collect();
    let half = M31(1 << 30);
    let mut cert = Vec::with_capacity(CERTIFICATE_BYTES);
    for b in 0..6 {
        let n = f.len() / 2;
        let (mut s0, mut s1, mut s2) = (F::ZERO, F::ZERO, F::ZERO);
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
        let r = t.scalar_f(ROW_ROUND + b as u8, &cert[40 * b..40 * b + 40], false);
        f = (0..n)
            .map(|m| f[2 * m].add(f[2 * m + 1].sub(f[2 * m]).mul(r)))
            .collect();
        u = (0..n)
            .map(|m| u[2 * m].add(u[2 * m + 1].sub(u[2 * m]).mul(r)))
            .collect();
    }
    buf[OFF_CERTIFICATE..OFF_GEOMETRY].copy_from_slice(&cert);
    buf[OFF_GEOMETRY..].copy_from_slice(&hints);
    Ok(buf)
}
'''


def edit_once(path: Path, old: str, new: str) -> None:
    s = path.read_text()
    cnt = s.count(old)
    assert cnt == 1, (str(path), cnt, old[:120])
    path.write_text(s.replace(old, new, 1))


def main() -> None:
    src = Path("crates/aspis-r1-cost-probe/src")
    (src / "f5_format.rs").write_text(F5_FORMAT_RS)
    (src / "f5_weights.rs").write_text(F5_WEIGHTS_RS)
    (src / "f5_verify.rs").write_text(F5_VERIFY_RS)
    (src / "f5_one_tx.rs").write_text(F5_ONE_TX_RS)

    edit_once(
        src / "lib.rs",
        "pub mod point_verify;",
        "pub mod point_verify;\npub mod f5_format;\npub mod f5_weights;\npub mod f5_verify;\npub mod f5_one_tx;",
    )

    # Wire programs/r1-cost-probe one-tx entrypoint to f5_one_tx (keeping E/R1 functions intact).
    edit_once(
        Path("programs/r1-cost-probe/src/lib.rs"),
        "const _:()=assert!(verifier::PROOF_BYTES==102039&&verifier::SPLIT==8);",
        "const _:()=assert!(aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES==95659&&verifier::SPLIT==8);",
    )

    owned = Path("programs/r1-cost-probe/src/r1_pool_adapter_owned.rs")
    edit_once(
        owned,
        "        || scanned.proof_length != verifier::candidate::one_tx::format::PROOF_BYTES\n",
        "        || scanned.proof_length != aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES\n",
    )
    edit_once(
        owned,
        "    #[cfg(feature = \"cu-profiling\")]\n"
        "    verifier::candidate::one_tx::verify(\n"
        "        statement.semantic_public(),\n"
        "        &proof_data[proof_start..proof_end],\n"
        "        super::super::SolanaDigest,\n"
        "        super::super::observer(),\n"
        "    )\n"
        "    .map_err(super::super::error)?;\n"
        "    #[cfg(not(feature = \"cu-profiling\"))]\n"
        "    verifier::candidate::one_tx::verify_unobserved(\n"
        "        statement.semantic_public(),\n"
        "        &proof_data[proof_start..proof_end],\n"
        "        super::super::SolanaDigest,\n"
        "    )\n"
        "    .map_err(super::super::error)?;",
        "    #[cfg(feature = \"cu-profiling\")]\n"
        "    aspis_r1_cost_probe::f5_one_tx::verify(\n"
        "        statement.semantic_public(),\n"
        "        &proof_data[proof_start..proof_end],\n"
        "        super::super::SolanaDigest,\n"
        "        super::super::observer(),\n"
        "    )\n"
        "    .map_err(super::super::error)?;\n"
        "    #[cfg(not(feature = \"cu-profiling\"))]\n"
        "    aspis_r1_cost_probe::f5_one_tx::verify_unobserved(\n"
        "        statement.semantic_public(),\n"
        "        &proof_data[proof_start..proof_end],\n"
        "        super::super::SolanaDigest,\n"
        "    )\n"
        "    .map_err(super::super::error)?;",
    )
    edit_once(
        owned,
        "    let proof_buffer_bytes = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + verifier::candidate::one_tx::format::PROOF_BYTES;\n"
        "    let proof_borrow = accounts[0].try_borrow_data()?;",
        "    let proof_buffer_bytes = POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES + aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES;\n"
        "    let proof_borrow = accounts[0].try_borrow_data()?;",
    )

    adapter = Path("programs/r1-cost-probe/src/r1_pool_adapter.rs")
    edit_once(
        adapter,
        "    // Aspis: the one-transaction entry reads the Aspis proof format.\n"
        "    let proof_length = verifier::candidate::one_tx::format::PROOF_BYTES;",
        "    // Aspis: the one-transaction entry reads the Aspis proof format.\n"
        "    let proof_length = aspis_r1_cost_probe::f5_one_tx::format::PROOF_BYTES;",
    )
    print("Applied f5_verifier.py cleanly.")


if __name__ == "__main__":
    main()
