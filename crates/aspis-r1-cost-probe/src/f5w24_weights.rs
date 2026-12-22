//! Final opening weights in native quintic F and hybrid decic G = F[Y]/(Y^2 + 1).
//!
//! Uses `crate::transport::TAU` (`[3, 4, 2, 0, 1]`), `crate::weights::{QUARTER, PERM}`,
//! heap-allocated F-valued OOD circle factors, and single-column F masking.
//! `at_table_g` accumulates the pure-F bilinear 4x4 matrix M[u][v] weighted by kappa^k
//! and contracts once against (alpha0^k, alpha1^k) in G.

use alloc::vec::Vec;
use aspis_core::field::decic::{Decic as G, DenseDotGF};
use aspis_core::field::quintic::{double_x_f, DenseDot, Quintic as F, QuinticCirclePoint};
use aspis_statement::pool_v1::f5_poseidon::{successor_point_f, xor12_point_f};
use crate::transport::{Variant, TAU};
use crate::verifier::Error;
use crate::weights::{PERM, QUARTER};

pub const S2_INACTIVE_GROUPS: [u8; 64] = [0, 1, 2, 3, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7, 7, 7, 7, 7, 4, 4, 5, 5, 6, 4, 5, 5, 5, 7, 7, 7, 4, 7, 7, 7, 7, 4, 5, 5, 5, 4, 5, 5, 6, 8, 9, 8, 10, 11, 2, 8, 10, 4, 5, 5, 6, 4, 5, 5, 6, 7, 7, 7, 7];
pub const S2_INACTIVE_MASKS: [u16; 12] = [32769, 49217, 49280, 16449, 32767, 16383, 49151, 65535, 49152, 57344, 49153, 33024];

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
fn accum_inactive_and_mask_f(m: &mut [[F; 4]; 4], point: &[F; 10], eq: &[F; 64], k4: F) {
    let groups = inactive_groups_f(eq);
    let s0 = groups[0].add(groups[1]).add(groups[3]).add(groups[4]).add(groups[5]).add(groups[6]).add(groups[7]).add(groups[10]);
    let s1 = groups[4].add(groups[5]).add(groups[6]).add(groups[7]);
    let s2 = groups[1].add(groups[3]).add(groups[4]).add(groups[5]).add(groups[6]).add(groups[7]);
    let s3 = groups[2].add(groups[4]).add(groups[5]).add(groups[6]).add(groups[7]);
    let s4 = groups[4].add(groups[5]).add(groups[6]).add(groups[7]).add(groups[11]);
    let s5 = groups[4].add(groups[5]).add(groups[6]).add(groups[7]).add(groups[9]);
    let s6 = groups[1].add(groups[2]).add(groups[3]).add(groups[4]).add(groups[7]).add(groups[8]).add(groups[9]).add(groups[10]);
    let s7 = groups[0].add(groups[1]).add(groups[2]).add(groups[6]).add(groups[7]).add(groups[8]).add(groups[9]).add(groups[10]).add(groups[11]);
    m[0][0] = s0;
    m[1][0] = s1;
    m[2][0] = s1;
    m[3][0] = s1;
    m[0][1] = s1;
    m[1][1] = s1;
    m[2][1] = s2;
    m[3][1] = s3;
    m[0][2] = s4;
    m[1][2] = s1;
    m[2][2] = s1;
    m[3][2] = s1;
    m[0][3] = s1;
    m[1][3] = s5;
    m[2][3] = s6;
    m[3][3] = s7;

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
                let g = S2_INACTIVE_GROUPS[j >> 4u32] as usize;
                if (S2_INACTIVE_MASKS[g] >> ((j & 15) as u32)) & 1 != 0 {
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
                    let factor = if row & (512 >> (i as u32)) == 0 {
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
                    prod = prod.mul(self.wide_factors[base + 4 * d + ((j >> ((2 * d) as u32)) & 3)]);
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
                let mut dd = DenseDot::new();
                dd.push(digits[d][1], self.wide_factors[off + 1]);
                dd.push(digits[d][2], self.wide_factors[off + 2]);
                dd.push(digits[d][3], self.wide_factors[off + 3]);
                let dot = digits[d][0].add(dd.finish());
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

        let a = powers_g::<4>(fold[0]);
        let b = powers_g::<4>(fold[1]);
        let a1 = a[PERM[1]];
        let a2 = a[PERM[2]];
        let a3 = a[PERM[3]];
        let mut r_row = [G::ZERO; 4];
        let mut v = 0;
        while v < 4 {
            let mut dg = DenseDotGF::new();
            dg.push(a1, m[1][v]);
            dg.push(a2, m[2][v]);
            dg.push(a3, m[3][v]);
            r_row[v] = dg.finish().add_f(m[0][v]);
            v += 1;
        }
        let mut total = r_row[0]
            .add(r_row[1].mul(b[PERM[1]]))
            .add(r_row[2].mul(b[PERM[2]]))
            .add(r_row[3].mul(b[PERM[3]]));

        let scale_g = |q: &[F; 10], d: usize, p: &[G; 4]| -> G {
            let x = q[9 - 2 * TAU[d]];
            let y = q[8 - 2 * TAU[d]];
            let lo = p[3].sub_f(F::ONE).mul_f_add(x, G::ONE);
            let hi = p[1].sub(p[2]).mul_f_add(x, p[2]);
            hi.sub(lo).mul_f_add(y, lo)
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
            let s0 = scale_g(q, 0, &a);
            let s1 = scale_g(q, 1, &b);
            total = total.add(s0.mul(s1).mul_f(sc));
            k += 1;
        }
        total.mul_m31(QUARTER.mul(QUARTER))
    }
}
