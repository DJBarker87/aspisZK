//! Final opening weights in native quintic F = M31[X]/(X^5 - X - 6).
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
