//! The generic field boundary shared by SPEC §§3–5.

use crate::field::{Quintic, WideExact, CM31, M31, P, QM31};

/// A field with a unital M31 embedding (the Lean `[Algebra (ZMod P) E]`).
///
/// Implementors must obey field laws, return `None` exactly at zero from
/// `try_inv`, and make arithmetic non-panicking. The existing F/K/E tower
/// implements this interface. Its legacy public raw F/K representatives must
/// be canonical, as required by SPEC §1; WideExact enforces that invariant.
pub trait CodeField: Copy + Eq {
    const ZERO: Self;
    const ONE: Self;
    fn from_m31(value: M31) -> Self;
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn neg(self) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn try_inv(self) -> Option<Self>;
}

macro_rules! arithmetic {
    ($t:ty) => {
        const ZERO: Self = <$t>::ZERO;
        const ONE: Self = <$t>::ONE;
        fn add(self, rhs: Self) -> Self {
            <$t>::add(self, rhs)
        }
        fn sub(self, rhs: Self) -> Self {
            <$t>::sub(self, rhs)
        }
        fn neg(self) -> Self {
            <$t>::neg(self)
        }
        fn mul(self, rhs: Self) -> Self {
            <$t>::mul(self, rhs)
        }
    };
}

impl CodeField for M31 {
    arithmetic!(M31);
    fn from_m31(value: M31) -> Self {
        M31(value.0 % P)
    }
    fn try_inv(self) -> Option<Self> {
        #[cfg(feature = "r0-op-count")]
        let _count = crate::r0_op_count::enter(crate::r0_op_count::Op::FInvGeneric);
        if self == Self::ZERO {
            None
        } else {
            Some(self.pow(u64::from(P - 2)))
        }
    }
}
impl CodeField for CM31 {
    arithmetic!(CM31);
    fn from_m31(value: M31) -> Self {
        CM31::from_m31(<M31 as CodeField>::from_m31(value))
    }
    fn try_inv(self) -> Option<Self> {
        let norm = self.a.mul(self.a).add(self.b.mul(self.b));
        let inverse = match <M31 as CodeField>::try_inv(norm) { Some(v) => v, None => return None };
        Some(Self {
            a: self.a.mul(inverse),
            b: self.b.neg().mul(inverse),
        })
    }
}
impl CodeField for QM31 {
    arithmetic!(QM31);
    fn from_m31(value: M31) -> Self {
        QM31::from_cm31(<CM31 as CodeField>::from_m31(value))
    }
    fn try_inv(self) -> Option<Self> {
        #[cfg(feature = "r0-op-count")]
        let _count = crate::r0_op_count::enter(crate::r0_op_count::Op::KInvGeneric);
        let r = CM31::new(M31(2), M31::ONE);
        let norm = self.c0.mul(self.c0).sub(r.mul(self.c1.mul(self.c1)));
        let inverse = match <CM31 as CodeField>::try_inv(norm) { Some(v) => v, None => return None };
        Some(Self {
            c0: self.c0.mul(inverse),
            c1: self.c1.neg().mul(inverse),
        })
    }
}
impl CodeField for Quintic {
    arithmetic!(Quintic);
    fn from_m31(value: M31) -> Self {
        Quintic::from_m31(<M31 as CodeField>::from_m31(value))
    }
    fn try_inv(self) -> Option<Self> {
        Quintic::try_inv(self)
    }
}
impl CodeField for WideExact {
    arithmetic!(WideExact);
    fn from_m31(value: M31) -> Self {
        Self::from_qm31(<QM31 as CodeField>::from_m31(value))
    }
    fn try_inv(self) -> Option<Self> {
        #[cfg(feature = "r0-op-count")]
        let _count = crate::r0_op_count::enter(crate::r0_op_count::Op::EInvGeneric);
        let norm = self
            .c0()
            .mul(self.c0())
            .sub(Self::U.mul(self.c1().mul(self.c1())));
        let inverse = match <QM31 as CodeField>::try_inv(norm) { Some(v) => v, None => return None };
        Some(Self::new(
            self.c0().mul(inverse),
            self.c1().neg().mul(inverse),
        ))
    }
}

#[cfg(test)]
mod r2h_try_inv_differential {
    //! Round 2h: the three `CodeField::try_inv` impls with `?` on an Option written as a one-line `match`. Each new
    //! body is compared with its body at cfcb11d3f2a (scalar.rs:61-68, 75-85, 92-104), kept verbatim below as a
    //! method of a test trait: the same value, or a panic with the same message in both.
    extern crate std;
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};
    use std::string::String;

    trait Frozen: Sized {
        fn frozen_try_inv(self) -> Option<Self>;
    }
    impl Frozen for CM31 {
        fn frozen_try_inv(self) -> Option<Self> {
            let norm = self.a.mul(self.a).add(self.b.mul(self.b));
            let inverse = <M31 as CodeField>::try_inv(norm)?;
            Some(Self {
                a: self.a.mul(inverse),
                b: self.b.neg().mul(inverse),
            })
        }
    }
    impl Frozen for QM31 {
        fn frozen_try_inv(self) -> Option<Self> {
            #[cfg(feature = "r0-op-count")]
            let _count = crate::r0_op_count::enter(crate::r0_op_count::Op::KInvGeneric);
            let r = CM31::new(M31(2), M31::ONE);
            let norm = self.c0.mul(self.c0).sub(r.mul(self.c1.mul(self.c1)));
            let inverse = <CM31 as CodeField>::try_inv(norm)?;
            Some(Self {
                c0: self.c0.mul(inverse),
                c1: self.c1.neg().mul(inverse),
            })
        }
    }
    impl Frozen for WideExact {
        fn frozen_try_inv(self) -> Option<Self> {
            #[cfg(feature = "r0-op-count")]
            let _count = crate::r0_op_count::enter(crate::r0_op_count::Op::EInvGeneric);
            let norm = self
                .c0()
                .mul(self.c0())
                .sub(Self::U.mul(self.c1().mul(self.c1())));
            let inverse = <QM31 as CodeField>::try_inv(norm)?;
            Some(Self::new(
                self.c0().mul(inverse),
                self.c1().neg().mul(inverse),
            ))
        }
    }

    /// The whole frozen chain: the frozen QM31 and WideExact bodies over the frozen bodies below them.
    fn frozen_chain_qm31(x: QM31) -> Option<QM31> {
        let r = CM31::new(M31(2), M31::ONE);
        let norm = x.c0.mul(x.c0).sub(r.mul(x.c1.mul(x.c1)));
        let inverse = norm.frozen_try_inv()?;
        Some(QM31 { c0: x.c0.mul(inverse), c1: x.c1.neg().mul(inverse) })
    }
    fn frozen_chain_wide(x: WideExact) -> Option<WideExact> {
        let norm = x.c0().mul(x.c0()).sub(WideExact::U.mul(x.c1().mul(x.c1())));
        let inverse = frozen_chain_qm31(norm)?;
        Some(WideExact::new(x.c0().mul(inverse), x.c1().neg().mul(inverse)))
    }

    fn payload(e: std::boxed::Box<dyn core::any::Any + Send>) -> String {
        e.downcast_ref::<&str>().map(|s| std::string::ToString::to_string(s))
            .or_else(|| e.downcast_ref::<String>().cloned()).unwrap_or_default()
    }
    fn outcome<T>(f: impl FnOnce() -> Option<T>) -> Result<Option<T>, String> {
        catch_unwind(AssertUnwindSafe(f)).map_err(payload)
    }

    /// Compares on one input; returns 1 when the result is None, which must happen exactly at zero.
    fn same_cm31(x: CM31) -> u64 {
        let new = outcome(|| <CM31 as CodeField>::try_inv(x));
        assert_eq!(new, outcome(|| x.frozen_try_inv()), "CM31 {x:?}");
        assert_eq!(matches!(new, Ok(None)), x == CM31::ZERO, "CM31 None exactly at zero {x:?}");
        matches!(new, Ok(None)) as u64
    }
    fn same_qm31(x: QM31) -> u64 {
        let new = outcome(|| <QM31 as CodeField>::try_inv(x));
        assert_eq!(new, outcome(|| x.frozen_try_inv()), "QM31 {x:?}");
        assert_eq!(new, outcome(|| frozen_chain_qm31(x)), "QM31 chain {x:?}");
        assert_eq!(matches!(new, Ok(None)), x == QM31::ZERO, "QM31 None exactly at zero {x:?}");
        matches!(new, Ok(None)) as u64
    }
    fn same_wide(x: WideExact) -> u64 {
        let new = outcome(|| <WideExact as CodeField>::try_inv(x));
        assert_eq!(new, outcome(|| x.frozen_try_inv()), "WideExact {x:?}");
        assert_eq!(new, outcome(|| frozen_chain_wide(x)), "WideExact chain {x:?}");
        assert_eq!(matches!(new, Ok(None)), x == WideExact::ZERO, "WideExact None exactly at zero {x:?}");
        matches!(new, Ok(None)) as u64
    }

    /// Canonical boundary limbs (the field elements are canonical by construction in the verifier).
    const EDGE: [u32; 7] = [0, 1, 2, 3, P / 2, P - 2, P - 1];

    fn cm(a: u32, b: u32) -> CM31 {
        CM31::new(M31(a), M31(b))
    }
    fn qm(l: [u32; 4]) -> QM31 {
        QM31 { c0: cm(l[0], l[1]), c1: cm(l[2], l[3]) }
    }

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn limb(&mut self) -> u32 {
            let r = self.next();
            if r % 8 == 0 { EDGE[((r >> 8) % 7) as usize] } else { ((r >> 32) % u64::from(P)) as u32 }
        }
    }

    #[test]
    fn r2h_cm31_try_inv_equals_frozen() {
        let (mut cases, mut nones) = (0u64, 0u64);
        for &a in &EDGE {
            for &b in &EDGE {
                nones += same_cm31(cm(a, b));
                cases += 1;
            }
        }
        // Every (v, 0) and (0, v) for v below 2^16, and the top 2^16 values below P.
        for v in (0..1u32 << 16).chain(P - (1 << 16)..P) {
            nones += same_cm31(cm(v, 0)) + same_cm31(cm(0, v));
            cases += 2;
        }
        let mut rng = Rng(0x2545_f491_4f6c_dd1d);
        for _ in 0..1_000_000u32 {
            nones += same_cm31(cm(rng.limb(), rng.limb()));
            cases += 1;
        }
        std::println!("r2h CM31 try_inv: {cases} cases ({} edge and line, 1000000 random), {nones} None (each at zero)", cases - 1_000_000);
    }

    #[test]
    fn r2h_qm31_try_inv_equals_frozen() {
        let (mut cases, mut nones) = (0u64, 0u64);
        for &a in &EDGE {
            for &b in &EDGE {
                for &c in &EDGE {
                    for &d in &EDGE {
                        nones += same_qm31(qm([a, b, c, d]));
                        cases += 1;
                    }
                }
            }
        }
        let mut rng = Rng(0x8f1b_bcdc_bfa5_3e0b);
        for _ in 0..1_000_000u32 {
            nones += same_qm31(qm([rng.limb(), rng.limb(), rng.limb(), rng.limb()]));
            cases += 1;
        }
        std::println!("r2h QM31 try_inv: {cases} cases ({} edge, 1000000 random), {nones} None (each at zero)", cases - 1_000_000);
    }

    #[test]
    fn r2h_wide_try_inv_equals_frozen() {
        let (mut cases, mut nones) = (0u64, 0u64);
        const E5: [u32; 5] = [0, 1, 2, P - 2, P - 1];
        let mut l = [0usize; 8];
        loop {
            let v: [u32; 8] = core::array::from_fn(|i| E5[l[i]]);
            nones += same_wide(WideExact::new(qm([v[0], v[1], v[2], v[3]]), qm([v[4], v[5], v[6], v[7]])));
            cases += 1;
            let mut i = 0;
            while i < 8 && l[i] == 4 {
                l[i] = 0;
                i += 1;
            }
            if i == 8 {
                break;
            }
            l[i] += 1;
        }
        let mut rng = Rng(0xa076_1d64_78bd_642f);
        for _ in 0..1_000_000u32 {
            let x = WideExact::new(
                qm([rng.limb(), rng.limb(), rng.limb(), rng.limb()]),
                qm([rng.limb(), rng.limb(), rng.limb(), rng.limb()]),
            );
            nones += same_wide(x);
            cases += 1;
        }
        std::println!("r2h WideExact try_inv: {cases} cases ({} edge, 1000000 random), {nones} None (each at zero)", cases - 1_000_000);
    }
}
