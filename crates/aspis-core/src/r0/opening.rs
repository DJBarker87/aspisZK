//! SPEC §6. The compact view uses two roots and authenticated opened values.
use super::{
    basis::NaturalBasis,
    chord::{self, FunctionalWeights, Secant},
    domain::Point,
    transport::COEFFICIENT_TO_ROW,
    Error, Message,
};
use crate::field::WideExact as E;

pub const LANES: usize = 29;
pub type Claims = [[E; LANES]; 3];
pub type Points = [[E; 10]; 3];
pub type Endpoints = [[E; 2]; LANES];
pub type Roots = [[u8; 32]; 2];
pub const COPY_ACTIVE_ROW_MASKS: [u16; 64] = [
    6144, 6144, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
    6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6144, 4097, 2048, 6145, 2049, 2048, 6145,
    2049, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145, 6145,
    6145, 6145, 6145, 6145, 6145, 4097, 6145, 6145, 4097, 26214, 26214, 26214, 26214, 26214, 26214,
    1749,
];
pub fn inactive(r: usize) -> Result<bool, Error> {
    if r >= 1024 {
        return Err(Error::IndexOutOfRange);
    }
    Ok(COPY_ACTIVE_ROW_MASKS[r / 16] & ROW_BIT[r % 16] == 0)
}
/// D13's inactive indicator in coefficient space: 1_I(π⁻¹(j)).
pub fn indicator() -> Message<E> {
    core::array::from_fn(|j| {
        let r = usize::from(COEFFICIENT_TO_ROW[j]);
        if (COPY_ACTIVE_ROW_MASKS[r / 16] >> (r % 16)) & 1 == 0 {
            E::ONE
        } else {
            E::ZERO
        }
    })
}
/// SPEC §6: A is MSB-first; points are LSB-first. xor12 flips bits 2,3.
pub fn points_from_alphas(a: &[E; 10]) -> Points {
    let p0 = core::array::from_fn(|b| a[9 - b]);
    let mut carry = E::ONE;
    // pv-aspis-r2s (extraction rewrite): p1 by a counted loop over b = 0..10
    // in place of `from_fn` with a closure that updated `carry`; the same
    // operations in the same order.
    let mut p1 = [E::ZERO; 10];
    let mut b = 0usize;
    while b < 10 {
        let x = p0[b];
        p1[b] = x.add(carry).sub(x.mul(carry).add(x.mul(carry)));
        carry = carry.mul(x);
        b += 1;
    }
    #[rustfmt::skip]
    let p2 = core::array::from_fn(|b| if b == 2 || b == 3 { E::ONE.sub(p0[b]) } else { p0[b] });
    [p0, p1, p2]
}
/// Semantic multilinear weights remain indexed by rows.
pub fn row_eq_weight(p: &[E; 10]) -> Message<E> {
    // pv-aspis-r2s (extraction rewrite): counted loops in place of `from_fn`
    // over the rows with a `fold` over b = 0..10; same products, same order.
    let mut out = [E::ZERO; super::MESSAGE_LEN];
    let mut r = 0usize;
    while r < super::MESSAGE_LEN {
        out[r] = row_eq_weight_at(p, r);
        r += 1;
    }
    out
}
/// D13: eq(p, π⁻¹(j)), paired with t ∘ π⁻¹ throughout the opening layer.
pub fn eq_weight(p: &[E; 10]) -> Message<E> {
    super::transport::to_coefficients(&row_eq_weight(p))
}
pub fn dot<const N: usize>(a: &[E; N], b: &[E; N]) -> E {
    a.iter().zip(b).fold(E::ZERO, |v, (&x, &y)| v.add(x.mul(y)))
}
pub fn powers<const N: usize>(x: E) -> [E; N] {
    let mut p = E::ONE;
    core::array::from_fn(|_| {
        let v = p;
        p = p.mul(x);
        v
    })
}
#[derive(Clone, Debug)]
pub struct OpeningData {
    pub roots: Roots,
    pub z: [Point<E>; 2],
    pub y: Endpoints,
    pub points: Points,
    pub claims: Claims,
    // The inactive set is fixed by COPY_ACTIVE_ROW_MASKS, never proof supplied.
}
impl OpeningData {
    pub fn line(&self) -> Secant<E> {
        Secant::from_points(self.z[0], self.z[1])
    }
    pub fn validate_points(&self) -> Result<(), Error> {
        if self.z[0] == self.z[1]
            || self.z.iter().any(|z| {
                !z.is_on_circle()
                    || (z.x.to_limbs()[1..].iter().all(|&v| v == 0)
                        && z.y.to_limbs()[1..].iter().all(|&v| v == 0))
            })
        {
            return Err(Error::InvalidPoints);
        }
        Ok(())
    }
    pub fn weights(&self, kappa: E) -> Message<E> {
        let eq = self.points.map(|p| eq_weight(&p));
        let k = powers::<4>(kappa);
        let i = indicator();
        core::array::from_fn(|r| {
            i[r].add(k[1].mul(eq[0][r]))
                .add(k[2].mul(eq[1][r]))
                .add(k[3].mul(eq[2][r]))
        })
    }
    pub fn claim(&self, gamma: E, v: E, kappa: E) -> E {
        let g = powers::<29>(gamma);
        let k = powers::<4>(kappa);
        (0..3).fold(v, |sum, j| sum.add(k[j + 1].mul(dot(&g, &self.claims[j]))))
    }
    pub fn interpolant_batch(&self, gamma: E) -> Result<Message<E>, Error> {
        let g = powers::<29>(gamma);
        let y =
            core::array::from_fn(|j| (0..29).fold(E::ZERO, |s, l| s.add(g[l].mul(self.y[l][j]))));
        chord::interpolant(self.z[0], self.z[1], y)
    }
    pub fn claim_prime(&self, gamma: E, v: E, kappa: E) -> Result<E, Error> {
        Ok(self
            .claim(gamma, v, kappa)
            .sub(dot(&self.weights(kappa), &self.interpolant_batch(gamma)?)))
    }
    pub fn q_weights(&self, basis: &NaturalBasis, kappa: E) -> Result<Message<E>, Error> {
        chord::quotient_weights(basis, self.line(), &self.weights(kappa))
    }
    pub fn total_weights(
        &self,
        basis: &NaturalBasis,
        kappa: E,
        tau: E,
    ) -> Result<Message<E>, Error> {
        let qw = self.q_weights(basis, kappa)?;
        let e1 = FunctionalWeights::e1(basis)?;
        let e2 = FunctionalWeights::e2(basis, self.line().b, self.line().c)?;
        Ok(core::array::from_fn(|r| {
            qw[r].add(tau.mul(e1[r])).add(tau.mul(tau).mul(e2[r]))
        }))
    }
}

/// pv-aspis-r2s: one row of `row_eq_weight` (the former inner `fold`): starting
/// from one, the product over b = 0..10, in order, of `1 - p[b]` when bit b of
/// `r` is zero and of `p[b]` otherwise.
fn row_eq_weight_at(p: &[E; 10], r: usize) -> E {
    let mut v = E::ONE;
    let mut b = 0u32;
    while b < 10 {
        #[rustfmt::skip]
        let factor = if (r >> b) & 1 == 0 { E::ONE.sub(p[b as usize]) } else { p[b as usize] };
        v = v.mul(factor);
        b += 1;
    }
    v
}

/// pv-aspis-r3c: `ROW_BIT[k]` is `1 << k`, for `inactive`: bit `r % 16` of a mask word is tested by `word &
/// ROW_BIT[r % 16]` in place of `(word >> (r % 16)) & 1`, so that no shift takes a `usize` amount and no cast is
/// put on one. The index `r % 16` is below 16.
const ROW_BIT: [u16; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32768];

/// Bodies of `points_from_alphas` and `row_eq_weight` at 6eccfb5dfa2, kept only
/// for the differential tests of the pv-aspis-r2s rewrites.
#[cfg(test)]
mod pv_aspis_r2s_tests {
    use super::*;

    fn points_from_alphas_old(a: &[E; 10]) -> Points {
        let p0 = core::array::from_fn(|b| a[9 - b]);
        let mut carry = E::ONE;
        let p1 = core::array::from_fn(|b| {
            let x = p0[b];
            let value = x.add(carry).sub(x.mul(carry).add(x.mul(carry)));
            carry = carry.mul(x);
            value
        });
        let p2 = core::array::from_fn(|b| {
            if b == 2 || b == 3 {
                E::ONE.sub(p0[b])
            } else {
                p0[b]
            }
        });
        [p0, p1, p2]
    }

    fn row_eq_weight_old(p: &[E; 10]) -> Message<E> {
        core::array::from_fn(|r| {
            (0..10).fold(E::ONE, |v, b| {
                v.mul(if (r >> b) & 1 == 0 {
                    E::ONE.sub(p[b])
                } else {
                    p[b]
                })
            })
        })
    }

    fn inactive_old(r: usize) -> Result<bool, Error> {
        if r >= 1024 {
            return Err(Error::IndexOutOfRange);
        }
        Ok((COPY_ACTIVE_ROW_MASKS[r / 16] >> (r % 16)) & 1 == 0)
    }

    fn sample(state: &mut u64) -> E {
        let mut limbs = [0u32; 8];
        for limb in &mut limbs {
            *state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            *limb = ((*state >> 33) % u64::from(crate::field::P)) as u32;
        }
        E::from_limbs(limbs).expect("canonical limbs")
    }

    #[test]
    fn pv_aspis_r2s_opening_rewrites_match_old_bodies() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for case in 0..24 {
            let mut a = [E::ZERO; 10];
            for (index, value) in a.iter_mut().enumerate() {
                *value = match (case, index % 3) {
                    (0, _) => E::ZERO,
                    (1, _) => E::ONE,
                    (2, 0) => E::ZERO,
                    (2, _) => E::ONE,
                    (3, 1) => E::ONE,
                    _ => sample(&mut state),
                };
            }
            assert!(points_from_alphas(&a) == points_from_alphas_old(&a), "case {case}");
            assert!(row_eq_weight(&a) == row_eq_weight_old(&a), "case {case}");
        }
        for r in 0..1100usize {
            assert_eq!(inactive(r).ok(), inactive_old(r).ok(), "row {r}");
            assert_eq!(inactive(r).is_err(), inactive_old(r).is_err(), "row {r}");
        }
        assert!(inactive(usize::MAX).is_err() && inactive_old(usize::MAX).is_err());
    }
}

/// pv-aspis-r3c: `inactive` against its body at 4e8dec876c7 (shift amount `r % 16` typed usize in place of u32).
#[cfg(test)]
mod pv_aspis_r3c_inactive {
    use super::*;

    fn inactive_pinned(r: usize) -> Result<bool, Error> {
        if r >= 1024 {
            return Err(Error::IndexOutOfRange);
        }
        Ok((COPY_ACTIVE_ROW_MASKS[r / 16] >> (r % 16)) & 1 == 0)
    }

    #[test]
    fn pv_aspis_r3c_inactive_matches_pinned() {
        for r in (0..4096usize).chain([usize::MAX / 2, usize::MAX - 1, usize::MAX]) {
            assert_eq!(inactive(r).ok(), inactive_pinned(r).ok(), "row {r}");
            assert_eq!(inactive(r).is_err(), inactive_pinned(r).is_err(), "row {r}");
            assert_eq!(inactive(r).is_err(), r >= 1024, "row {r}");
        }
    }
}

/// pv-aspis-r3c: `points_from_alphas` against its body at 4e8dec876c7 (`p1` by `from_fn` with a closure
/// that updates `carry`).
#[cfg(test)]
mod pv_aspis_r3c_points_from_alphas {
    use super::*;

    fn points_from_alphas_pinned(a: &[E; 10]) -> Points {
        let p0 = core::array::from_fn(|b| a[9 - b]);
        let mut carry = E::ONE;
        let p1 = core::array::from_fn(|b| {
            let x = p0[b];
            let value = x.add(carry).sub(x.mul(carry).add(x.mul(carry)));
            carry = carry.mul(x);
            value
        });
        let p2 = core::array::from_fn(|b| {
            if b == 2 || b == 3 {
                E::ONE.sub(p0[b])
            } else {
                p0[b]
            }
        });
        [p0, p1, p2]
    }

    pub(super) fn sample(state: &mut u64) -> E {
        let mut limbs = [0u32; 8];
        for limb in &mut limbs {
            *state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            *limb = ((*state >> 33) % u64::from(crate::field::P)) as u32;
        }
        E::from_limbs(limbs).expect("canonical limbs")
    }

    pub(super) fn case_input(case: usize, state: &mut u64) -> [E; 10] {
        let mut a = [E::ZERO; 10];
        for (index, value) in a.iter_mut().enumerate() {
            *value = match (case, index % 3) {
                (0, _) => E::ZERO,
                (1, _) => E::ONE,
                (2, 0) => E::ZERO,
                (2, _) => E::ONE,
                (3, 1) => E::ONE,
                (4, _) => E::ZERO.sub(E::ONE),
                _ => sample(state),
            };
        }
        a
    }

    #[test]
    fn pv_aspis_r3c_points_from_alphas_matches_pinned() {
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        for case in 0..256 {
            let a = case_input(case, &mut state);
            assert!(points_from_alphas(&a) == points_from_alphas_pinned(&a), "case {case}");
        }
    }
}

/// pv-aspis-r3c: `row_eq_weight` against its body at 4e8dec876c7 (`from_fn` over the rows with a `fold`).
#[cfg(test)]
mod pv_aspis_r3c_row_eq_weight {
    use super::*;

    fn row_eq_weight_pinned(p: &[E; 10]) -> Message<E> {
        core::array::from_fn(|r| {
            (0..10).fold(E::ONE, |v, b| {
                v.mul(if (r >> b) & 1 == 0 {
                    E::ONE.sub(p[b])
                } else {
                    p[b]
                })
            })
        })
    }

    #[test]
    fn pv_aspis_r3c_row_eq_weight_matches_pinned() {
        let mut state = 0x4528_21e6_38d0_1377u64;
        for case in 0..48 {
            let p = pv_aspis_r3c_points_from_alphas::case_input(case, &mut state);
            assert!(row_eq_weight(&p) == row_eq_weight_pinned(&p), "case {case}");
        }
    }
}

#[cfg(test)]
mod pv_aspis_r3c_row_bit {
    #[test]
    fn pv_aspis_r3c_row_bit_is_one_shifted() {
        for k in 0..16usize {
            assert_eq!(super::ROW_BIT[k], 1u16 << k, "{k}");
            for word in [0u16, 1, 0x8000, 0xffff, 6144, 6145, 26214, 1749, 0x5555, 0xaaaa] {
                assert_eq!(word & super::ROW_BIT[k] == 0, (word >> k) & 1 == 0, "{word} {k}");
            }
        }
    }
}
