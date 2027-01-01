//! Quadratic extension G = F[Y] / (Y^2 + 1) over F = M31[X] / (X^5 - X - 6).
//!
//! Because p = 2^31 - 1 == 3 (mod 4) and [F : M31] = 5 is odd, (p^5 - 1)/2 is odd,
//! so (-1)^((p^5 - 1)/2) = -1 in F and Y^2 + 1 is irreducible over F.
//! Thus |G| = p^10 ~ 2^310.000000 and Karatsuba multiplication uses 3 F::mul_raw with
//! zero constant multiplications for Y^2 = -1.
#![allow(clippy::should_implement_trait)]

#[cfg(not(feature = "sbpf-vercrate"))] use super::quintic::{gamma_sample_f, inv_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64};
use super::M31;

#[cfg(not(feature = "sbpf-vercrate"))] #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Decic {
    pub lo: F,
    pub hi: F,
}

#[cfg(not(feature = "sbpf-vercrate"))] impl Decic {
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
#[cfg(not(feature = "sbpf-vercrate"))] pub struct DenseDotGF {
    lo: DenseDot,
    hi: DenseDot,
}

#[cfg(not(feature = "sbpf-vercrate"))] impl DenseDotGF {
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

#[cfg(not(feature = "sbpf-vercrate"))] impl Default for DenseDotGF {
    fn default() -> Self {
        Self::new()
    }
}

/// Sample a uniform element of G from two domain-separated 256-bit SHA-256 blocks.
/// Exact maximum atom: a_5^2 = 2^-310.000000.
#[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]
pub fn ordinary_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: ordinary_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}

/// Sample a nonzero element of (F \ {0}) x F subset G \ {0} from two 256-bit blocks.
/// Zero abort probability; exact maximum atom: a_{5,nz} * a_5 = 2^-310.000000.
#[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]
pub fn gamma_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    Decic {
        lo: gamma_sample_f(block0),
        hi: ordinary_sample_f(block1),
    }
}

#[cfg(feature = "sbpf-vercrate")]
use super::quintic::Quintic as F;

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Decic {
    pub lo: F,
    pub hi: F,
}

#[cfg(feature = "sbpf-vercrate")]
impl Decic {
    pub const ZERO: Self = Self {
        lo: F(solmath_fields::Decic::ZERO.lo.0),
        hi: F(solmath_fields::Decic::ZERO.hi.0),
    };
    pub const ONE: Self = Self {
        lo: F(solmath_fields::Decic::ONE.lo.0),
        hi: F(solmath_fields::Decic::ONE.hi.0),
    };
    pub const Y: Self = Self {
        lo: F(solmath_fields::Decic::Y.lo.0),
        hi: F(solmath_fields::Decic::Y.hi.0),
    };

    #[inline(always)]
    pub const fn new(lo: F, hi: F) -> Self {
        let r = solmath_fields::Decic::new(
            solmath_fields::Quintic(lo.0),
            solmath_fields::Quintic(hi.0),
        );
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub const fn from_f(lo: F) -> Self {
        let r = solmath_fields::Decic::from_f(solmath_fields::Quintic(lo.0));
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        let r = solmath_fields::Decic::from_m31(solmath_fields::M31::reduce(v.0 as u64));
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        match solmath_fields::Decic::from_le_bytes(b) {
            Some(r) => Some(Self {
                lo: F(r.lo.0),
                hi: F(r.hi.0),
            }),
            None => None,
        }
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 40] {
        solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        )
        .to_le_bytes()
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let b = solmath_fields::Decic::new(
            solmath_fields::Quintic(rhs.lo.0),
            solmath_fields::Quintic(rhs.hi.0),
        );
        let r = a.add(b);
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn add_f(self, rhs: F) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.add_f(solmath_fields::Quintic(rhs.0));
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let b = solmath_fields::Decic::new(
            solmath_fields::Quintic(rhs.lo.0),
            solmath_fields::Quintic(rhs.hi.0),
        );
        let r = a.sub(b);
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn sub_f(self, rhs: F) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.sub_f(solmath_fields::Quintic(rhs.0));
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.neg();
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.double();
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn mul_m31(self, rhs: M31) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.mul_m31(solmath_fields::M31::reduce(rhs.0 as u64));
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn mul_f(self, rhs: F) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.mul_f(solmath_fields::Quintic(rhs.0));
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn mul_f_add(self, rhs: F, add: Self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let c = solmath_fields::Decic::new(
            solmath_fields::Quintic(add.lo.0),
            solmath_fields::Quintic(add.hi.0),
        );
        let r = a.mul_f_add(solmath_fields::Quintic(rhs.0), c);
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let b = solmath_fields::Decic::new(
            solmath_fields::Quintic(rhs.lo.0),
            solmath_fields::Quintic(rhs.hi.0),
        );
        let r = a.mul(b);
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let b = solmath_fields::Decic::new(
            solmath_fields::Quintic(rhs.lo.0),
            solmath_fields::Quintic(rhs.hi.0),
        );
        let c = solmath_fields::Decic::new(
            solmath_fields::Quintic(add.lo.0),
            solmath_fields::Quintic(add.hi.0),
        );
        let r = a.mul_add(b, c);
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        let r = a.square();
        Self {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }

    #[inline(always)]
    pub fn try_inv(self) -> Option<Self> {
        let a = solmath_fields::Decic::new(
            solmath_fields::Quintic(self.lo.0),
            solmath_fields::Quintic(self.hi.0),
        );
        match a.try_inv() {
            Some(r) => Some(Self {
                lo: F(r.lo.0),
                hi: F(r.hi.0),
            }),
            None => None,
        }
    }
}

#[cfg(feature = "sbpf-vercrate")]
pub struct DenseDotGF(solmath_fields::decic::DenseDotGF);

#[cfg(feature = "sbpf-vercrate")]
impl DenseDotGF {
    #[inline(always)]
    pub fn new() -> Self {
        Self(solmath_fields::decic::DenseDotGF::new())
    }

    #[inline(always)]
    pub fn push(&mut self, g: Decic, f: F) {
        self.0.push(
            solmath_fields::Decic::new(
                solmath_fields::Quintic(g.lo.0),
                solmath_fields::Quintic(g.hi.0),
            ),
            solmath_fields::Quintic(f.0),
        );
    }

    #[inline(always)]
    pub fn finish(self) -> Decic {
        let r = self.0.finish();
        Decic {
            lo: F(r.lo.0),
            hi: F(r.hi.0),
        }
    }
}

#[cfg(feature = "sbpf-vercrate")]
impl Default for DenseDotGF {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn ordinary_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    let r = solmath_fields::decic::ordinary_sample_g(block0, block1);
    Decic {
        lo: F(r.lo.0),
        hi: F(r.hi.0),
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn gamma_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {
    let r = solmath_fields::decic::gamma_sample_g(block0, block1);
    Decic {
        lo: F(r.lo.0),
        hi: F(r.hi.0),
    }
}
