#!/usr/bin/env python3
"""VERCRATE-FULL verifier-only overlay on top of FOLDPIN (V2-PIN-9 + overlay_foldpin.py).

Routes EVERY mapped M31, Quintic and Decic item in `aspis-core` (per
`solmath-fields` 0.1.0 `verifier-api.md`) to the frozen `solmath-fields` 0.1.0
crate behind an opt-in Cargo feature `sbpf-vercrate` enabled only by
`programs/r1-cost-probe`'s `aspis` feature, and gates out `aspis-core`'s own
copies of those items so ONE implementation is compiled into the verifier.

Items marked "stays in Aspis" in `verifier-api.md` (verifier-specific
`lane_vals_f` grouping, constraint folding, FOLDPIN variant C call structure,
`CM31`, `QM31`, `WideExact`, `CodeField`, and legacy V1 `M31` helpers) remain
in Aspis.  Every existing V2-PIN-9 item keeps its original line and column
positions when `sbpf-vercrate` is off, so Pool, Registry, Upload, the host
prover, the CLI wallet and the browser WASM bundle remain byte-identical.

usage: overlay_vercrate_full.py SRC_ROOT [--solmath-src PATH] [--check]
"""
from __future__ import annotations

import argparse
import hashlib
import re
import shutil
from pathlib import Path

CORE_CARGO = "crates/aspis-core/Cargo.toml"
VERIFIER_CARGO = "programs/r1-cost-probe/Cargo.toml"
FIELD = "crates/aspis-core/src/field.rs"
QUINTIC = "crates/aspis-core/src/field/quintic.rs"
DECIC = "crates/aspis-core/src/field/decic.rs"
CARGO_LOCK = "Cargo.lock"

FOLDPIN_SHA256: dict[str, set[str]] = {
    CORE_CARGO: {"28c9731dc9d183b742b1d9528dab68871e82b148f701226fbd8b141ff38a60f5"},
    VERIFIER_CARGO: {
        "309858a4e4b50a6762f96647a6a22bb21249a1bd5082f0603a09ec8e32e71187",  # SBF/verifier tree (cdylib)
        "2189560d4f4f6336f3cbdaa76c69ba9fdc6249fa47e0e227704f864c7c453561",  # main/extraction tree (cdylib+lib)
    },
    FIELD: {"fc2bc2dfc92cea78c403de7ac9f1b27396631877b295dd059474c0e00f8fe7ef"},
    QUINTIC: {"033baaf0ec58a1baa1bcdfd4b7bf78e9a8bc0a1987315c102966fdf66bb925b8"},
    DECIC: {"ab4ce7f2a9d9005b894eafd68f58fc25b03cb3a22f7d2b7af76a7eef94fd7d57"},
}

P3_BABY_BEAR_061 = (
    '[[package]]\n'
    'name = "p3-baby-bear"\n'
    'version = "0.6.1"\n'
    'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
    'checksum = "675a4529a10df3f0ba8545918497e51588ca2357e1ffb6a680b2f355d37a059b"\n'
    'dependencies = [\n'
    ' "p3-challenger",\n'
    ' "p3-field",\n'
    ' "p3-mds",\n'
    ' "p3-monty-31",\n'
    ' "p3-poseidon1",\n'
    ' "p3-poseidon2",\n'
    ' "p3-symmetric",\n'
    ' "rand 0.10.2",\n'
    ']\n\n'
)

P3_KOALA_BEAR_061 = (
    '[[package]]\n'
    'name = "p3-koala-bear"\n'
    'version = "0.6.1"\n'
    'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
    'checksum = "ece8de9ff98a07085266a7ff5ec54e768ab87309150bb90d8408f544bc1c6e19"\n'
    'dependencies = [\n'
    ' "p3-challenger",\n'
    ' "p3-field",\n'
    ' "p3-mds",\n'
    ' "p3-monty-31",\n'
    ' "p3-poseidon1",\n'
    ' "p3-poseidon2",\n'
    ' "p3-symmetric",\n'
    ' "rand 0.10.2",\n'
    ']\n\n'
)

SOLMATH_FIELDS_BLOCK_061 = (
    '[[package]]\n'
    'name = "solmath-fields"\n'
    'version = "0.1.0"\n'
    'dependencies = [\n'
    ' "p3-baby-bear",\n'
    ' "p3-field",\n'
    ' "p3-koala-bear",\n'
    ' "p3-mersenne-31",\n'
    ' "p3-poseidon2",\n'
    ' "p3-symmetric",\n'
    ']\n\n'
)


def rep(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"{label}: expected 1 match, found {n}")
    return text.replace(old, new, 1)


def insert_pkg_sorted(lock_text: str, pkg_name: str, pkg_block: str) -> str:
    if f'name = "{pkg_name}"\n' in lock_text:
        return lock_text
    for m in re.finditer(r'\[\[package\]\]\nname = "([^"]+)"\n', lock_text):
        if m.group(1) > pkg_name:
            return lock_text[: m.start()] + pkg_block + lock_text[m.start() :]
    return lock_text.rstrip() + "\n\n" + pkg_block.rstrip() + "\n"


def patch_cargo_lock(lock_text: str, solmath_cargo: str | None) -> str:
    m = re.search(
        r'(\[\[package\]\]\nname = "aspis-core"\nversion = "[^"]+"\ndependencies = \[\n)(.*?)(\n\])',
        lock_text,
        flags=re.S,
    )
    if not m:
        raise SystemExit("Cargo.lock: aspis-core package block not found")
    deps = [line for line in m.group(2).splitlines() if line.strip()]
    if ' "solmath-fields",' not in deps:
        deps.append(' "solmath-fields",')
        deps.sort()
    lock_text = lock_text[: m.start(2)] + "\n".join(deps) + lock_text[m.end(2) :]
    if 'name = "solmath-fields"\n' not in lock_text:
        # Only insert the 0.6.1 dev-dependency entries when solmath-fields pins p3 0.6.1.
        # For 0.8.0 dev-dependencies, callers either use registry mode (zero deps) or
        # regenerate the lockfile offline once against the vendored crate.
        if solmath_cargo is None or '"=0.6.1"' in solmath_cargo:
            lock_text = insert_pkg_sorted(lock_text, "p3-baby-bear", P3_BABY_BEAR_061)
            lock_text = insert_pkg_sorted(lock_text, "p3-koala-bear", P3_KOALA_BEAR_061)
            lock_text = insert_pkg_sorted(lock_text, "solmath-fields", SOLMATH_FIELDS_BLOCK_061)
    return lock_text


# ---------------------------------------------------------------- field.rs
FIELD_APPEND = """
#[cfg(feature = "sbpf-vercrate")]
pub const P: u32 = solmath_fields::P;

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
fn reduce_u64(x: u64) -> u32 {
    solmath_fields::M31::reduce(x).get()
}

#[cfg(feature = "sbpf-vercrate")]
impl M31 {
    pub const ZERO: M31 = M31(solmath_fields::M31::ZERO.get());
    pub const ONE: M31 = M31(solmath_fields::M31::ONE.get());

    #[inline(always)]
    pub fn add(self, rhs: M31) -> M31 {
        let a = solmath_fields::M31::reduce(self.0 as u64);
        let b = solmath_fields::M31::reduce(rhs.0 as u64);
        M31(a.add(b).get())
    }

    #[inline(always)]
    pub fn sub(self, rhs: M31) -> M31 {
        let a = solmath_fields::M31::reduce(self.0 as u64);
        let b = solmath_fields::M31::reduce(rhs.0 as u64);
        M31(a.sub(b).get())
    }

    #[inline(always)]
    pub fn neg(self) -> M31 {
        let a = solmath_fields::M31::reduce(self.0 as u64);
        M31(a.neg().get())
    }

    #[inline(always)]
    pub fn mul(self, rhs: M31) -> M31 {
        let a = solmath_fields::M31::reduce(self.0 as u64);
        let b = solmath_fields::M31::reduce(rhs.0 as u64);
        M31(a.mul(b).get())
    }

    #[inline(always)]
    pub fn reduce_u62(value: u64) -> M31 {
        M31(solmath_fields::M31::reduce(value).get())
    }

    #[inline(always)]
    pub fn reduce_u64(value: u64) -> M31 {
        M31(solmath_fields::M31::reduce(value).get())
    }

    #[inline(always)]
    pub fn double(self) -> M31 {
        let a = solmath_fields::M31::reduce(self.0 as u64);
        M31(a.double().get())
    }

    pub fn inv(self) -> M31 {
        let a = solmath_fields::M31::reduce(self.0 as u64);
        match a.try_inv() {
            Some(v) => M31(v.get()),
            None => panic!("inverse of zero"),
        }
    }

    #[inline(always)]
    pub fn from_le_bytes(bytes: [u8; 4]) -> Option<M31> {
        match solmath_fields::M31::from_le_bytes(bytes) {
            Some(v) => Some(M31(v.get())),
            None => None,
        }
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 4] {
        solmath_fields::M31::reduce(self.0 as u64).to_le_bytes()
    }
}
"""

# ---------------------------------------------------------------- quintic.rs
QUINTIC_APPEND = """
#[cfg(feature = "sbpf-vercrate")]
pub use solmath_fields::quintic::{fold_m31, red1, red_u64, FROB1, FROB2, P_U32, P_U64};

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Quintic(pub [u32; 5]);

#[cfg(feature = "sbpf-vercrate")]
impl Quintic {
    pub const ZERO: Self = Self(solmath_fields::Quintic::ZERO.0);
    pub const ONE: Self = Self(solmath_fields::Quintic::ONE.0);
    pub const X: Self = Self(solmath_fields::Quintic::X.0);

    #[inline(always)]
    pub const fn from_m31(v: M31) -> Self {
        Self(solmath_fields::Quintic::from_m31(solmath_fields::M31::reduce(v.0 as u64)).0)
    }

    #[inline(always)]
    pub fn from_limbs(limbs: [u32; 5]) -> Option<Self> {
        match solmath_fields::Quintic::from_limbs(limbs) {
            Some(v) => Some(Self(v.0)),
            None => None,
        }
    }

    #[inline(always)]
    pub const fn to_limbs(self) -> [u32; 5] {
        solmath_fields::Quintic(self.0).to_limbs()
    }

    #[inline(always)]
    pub fn from_le_bytes(b: &[u8]) -> Option<Self> {
        match solmath_fields::Quintic::from_le_bytes(b) {
            Some(v) => Some(Self(v.0)),
            None => None,
        }
    }

    #[inline(always)]
    pub fn to_le_bytes(self) -> [u8; 20] {
        solmath_fields::Quintic(self.0).to_le_bytes()
    }

    #[inline(always)]
    pub fn write_le_bytes(self, out: &mut [u8; 20]) {
        solmath_fields::Quintic(self.0).write_le_bytes(out)
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self(solmath_fields::Quintic(self.0).add(solmath_fields::Quintic(rhs.0)).0)
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self(solmath_fields::Quintic(self.0).sub(solmath_fields::Quintic(rhs.0)).0)
    }

    #[inline(always)]
    pub fn neg(self) -> Self {
        Self(solmath_fields::Quintic(self.0).neg().0)
    }

    #[inline(always)]
    pub fn double(self) -> Self {
        Self(solmath_fields::Quintic(self.0).double().0)
    }

    #[inline(always)]
    pub fn mul_m31(self, rhs: M31) -> Self {
        Self(
            solmath_fields::Quintic(self.0)
                .mul_m31(solmath_fields::M31::reduce(rhs.0 as u64))
                .0,
        )
    }

    #[inline(always)]
    pub fn mul_raw(self, rhs: Self) -> [u64; 5] {
        solmath_fields::Quintic(self.0).mul_raw(solmath_fields::Quintic(rhs.0))
    }

    #[inline(always)]
    pub fn mul_lazy(self, rhs: Self) -> [u64; 5] {
        solmath_fields::Quintic(self.0).mul_lazy(solmath_fields::Quintic(rhs.0))
    }

    #[inline(always)]
    pub fn mul_double(self, rhs: Self) -> Self {
        Self(solmath_fields::Quintic(self.0).mul_double(solmath_fields::Quintic(rhs.0)).0)
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        Self(solmath_fields::Quintic(self.0).mul(solmath_fields::Quintic(rhs.0)).0)
    }

    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        Self(
            solmath_fields::Quintic(self.0)
                .mul_add(solmath_fields::Quintic(rhs.0), solmath_fields::Quintic(add.0))
                .0,
        )
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        Self(solmath_fields::Quintic(self.0).square().0)
    }

    #[inline(always)]
    pub fn pow5(self) -> Self {
        Self(solmath_fields::Quintic(self.0).pow5().0)
    }

    #[inline(always)]
    pub fn pow(self, exp: u64) -> Self {
        Self(solmath_fields::Quintic(self.0).pow(exp).0)
    }

    #[inline(always)]
    pub fn add_m31(self, c: u32) -> Self {
        Self(solmath_fields::Quintic(self.0).add_m31(c).0)
    }

    #[inline(always)]
    pub fn try_inv(self) -> Option<Self> {
        match solmath_fields::Quintic(self.0).try_inv() {
            Some(v) => Some(Self(v.0)),
            None => None,
        }
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy)]
pub struct Prepared(solmath_fields::quintic::Prepared);

#[cfg(feature = "sbpf-vercrate")]
impl Prepared {
    #[inline(always)]
    pub fn new(value: Quintic) -> Self {
        Self(solmath_fields::quintic::Prepared::new(solmath_fields::Quintic(value.0)))
    }

    #[inline(always)]
    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {
        Quintic(
            self.0
                .mul_add(solmath_fields::Quintic(x.0), solmath_fields::Quintic(add.0))
                .0,
        )
    }

    #[inline(always)]
    pub fn mul(&self, x: Quintic) -> Quintic {
        Quintic(self.0.mul(solmath_fields::Quintic(x.0)).0)
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn pack_base4(x: &[Quintic]) -> Quintic {
    let tmp = [
        solmath_fields::Quintic(x[0].0),
        solmath_fields::Quintic(x[1].0),
        solmath_fields::Quintic(x[2].0),
        solmath_fields::Quintic(x[3].0),
    ];
    Quintic(solmath_fields::quintic::pack_base4(&tmp).0)
}

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy)]
pub struct DenseDot(solmath_fields::quintic::DenseDot);

#[cfg(feature = "sbpf-vercrate")]
impl DenseDot {
    #[inline(always)]
    pub fn new() -> Self {
        Self(solmath_fields::quintic::DenseDot::new())
    }

    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: Quintic) {
        self.0
            .push(solmath_fields::Quintic(x.0), solmath_fields::Quintic(y.0));
    }

    #[inline(always)]
    pub fn finish(self) -> Quintic {
        Quintic(self.0.finish().0)
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy)]
pub struct ScalarDot(solmath_fields::quintic::ScalarDot);

#[cfg(feature = "sbpf-vercrate")]
impl ScalarDot {
    #[inline(always)]
    pub fn new() -> Self {
        Self(solmath_fields::quintic::ScalarDot::new())
    }

    #[inline(always)]
    pub fn push(&mut self, x: Quintic, y: M31) {
        self.0.push(
            solmath_fields::Quintic(x.0),
            solmath_fields::M31::reduce(y.0 as u64),
        );
    }

    #[inline(always)]
    pub fn finish(self) -> Quintic {
        Quintic(self.0.finish().0)
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn m31_dot(x: &[Quintic], w: &[M31]) -> Quintic {
    let mut dot = ScalarDot::new();
    let mut i = 0usize;
    while i < x.len() {
        dot.push(x[i], w[i]);
        i += 1;
    }
    dot.finish()
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn sum_products3_prepared(x: &[Prepared; 3], y: &[Quintic; 3]) -> Quintic {
    let xp = [x[0].0, x[1].0, x[2].0];
    let yp = [
        solmath_fields::Quintic(y[0].0),
        solmath_fields::Quintic(y[1].0),
        solmath_fields::Quintic(y[2].0),
    ];
    Quintic(solmath_fields::quintic::sum_products3_prepared(&xp, &yp).0)
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn sum_products2(x: [Quintic; 2], y: [Quintic; 2]) -> Quintic {
    Quintic(
        solmath_fields::quintic::sum_products2(
            [solmath_fields::Quintic(x[0].0), solmath_fields::Quintic(x[1].0)],
            [solmath_fields::Quintic(y[0].0), solmath_fields::Quintic(y[1].0)],
        )
        .0,
    )
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn sum_products3(x: [Quintic; 3], y: [Quintic; 3]) -> Quintic {
    Quintic(
        solmath_fields::quintic::sum_products3(
            [
                solmath_fields::Quintic(x[0].0),
                solmath_fields::Quintic(x[1].0),
                solmath_fields::Quintic(x[2].0),
            ],
            [
                solmath_fields::Quintic(y[0].0),
                solmath_fields::Quintic(y[1].0),
                solmath_fields::Quintic(y[2].0),
            ],
        )
        .0,
    )
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn sum_products4(x: [Quintic; 4], y: [Quintic; 4]) -> Quintic {
    Quintic(
        solmath_fields::quintic::sum_products4(
            [
                solmath_fields::Quintic(x[0].0),
                solmath_fields::Quintic(x[1].0),
                solmath_fields::Quintic(x[2].0),
                solmath_fields::Quintic(x[3].0),
            ],
            [
                solmath_fields::Quintic(y[0].0),
                solmath_fields::Quintic(y[1].0),
                solmath_fields::Quintic(y[2].0),
                solmath_fields::Quintic(y[3].0),
            ],
        )
        .0,
    )
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn frob_apply(a: Quintic, mat: &[[u64; 5]; 4]) -> Quintic {
    Quintic(solmath_fields::quintic::frob_apply(solmath_fields::Quintic(a.0), mat).0)
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn m31_inv(x: M31) -> M31 {
    match solmath_fields::M31::reduce(x.0 as u64).try_inv() {
        Some(v) => M31(v.get()),
        None => M31::ZERO,
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn inv_f(x: Quintic) -> Option<Quintic> {
    match solmath_fields::quintic::inv_f(solmath_fields::Quintic(x.0)) {
        Some(v) => Some(Quintic(v.0)),
        None => None,
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct QuinticCirclePoint {
    pub x: Quintic,
    pub y: Quintic,
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn double_x_f(x: Quintic) -> Quintic {
    Quintic(solmath_fields::quintic::double_x_f(solmath_fields::Quintic(x.0)).0)
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn circle_point_from_param_f(t: Quintic) -> Option<QuinticCirclePoint> {
    match solmath_fields::quintic::circle_point_from_param_f(solmath_fields::Quintic(t.0)) {
        Some(pt) => Some(QuinticCirclePoint {
            x: Quintic(pt.x.0),
            y: Quintic(pt.y.0),
        }),
        None => None,
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn ordinary_sample_f(block: &[u8; 32]) -> Quintic {
    Quintic(solmath_fields::quintic::ordinary_sample_f(block).0)
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn gamma_sample_f(block: &[u8; 32]) -> Quintic {
    Quintic(solmath_fields::quintic::gamma_sample_f(block).0)
}
"""

# ---------------------------------------------------------------- decic.rs
DECIC_APPEND = """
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
"""


def transform(root: Path, solmath_src: Path | None) -> dict[str, str]:
    for rel, allowed in FOLDPIN_SHA256.items():
        p = root / rel
        if not p.is_file():
            raise SystemExit(f"missing {rel} under {root}")
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        if got not in allowed:
            exp = "/".join(sorted(x[:12] for x in allowed))
            raise SystemExit(f"{rel}: expected FOLDPIN SHA-256 {exp}, got {got[:12]}")

    out: dict[str, str] = {}

    # crates/aspis-core/Cargo.toml
    t = (root / CORE_CARGO).read_text()
    t = rep(
        t,
        "sbpf-mod64-fold = []\n",
        "sbpf-mod64-fold = []\n"
        "# Verifier-only full delegation of M31/Quintic/Decic field arithmetic to solmath-fields.\n"
        'sbpf-vercrate = ["sbpf-mod64-fold", "dep:solmath-fields"]\n',
        f"{CORE_CARGO} feat",
    )
    t = rep(
        t,
        "[dependencies]\n",
        "[dependencies]\n"
        'solmath-fields = { path = "../solmath-fields", default-features = false, features = ["m31"], optional = true }\n',
        f"{CORE_CARGO} dep",
    )
    out[CORE_CARGO] = t

    # programs/r1-cost-probe/Cargo.toml
    t = (root / VERIFIER_CARGO).read_text()
    t = rep(
        t,
        '    "sbpf-mod64-fold",\n',
        '    "sbpf-mod64-fold",\n    "sbpf-vercrate",\n',
        f"{VERIFIER_CARGO} aspis",
    )
    t = rep(
        t,
        'sbpf-mod64-fold = ["aspis-core/sbpf-mod64-fold", "aspis-r1-cost-probe/sbpf-mod64-fold"]\n',
        'sbpf-mod64-fold = ["aspis-core/sbpf-mod64-fold", "aspis-r1-cost-probe/sbpf-mod64-fold"]\n'
        'sbpf-vercrate = ["aspis-core/sbpf-vercrate"]\n',
        f"{VERIFIER_CARGO} feat",
    )
    out[VERIFIER_CARGO] = t

    # crates/aspis-core/src/field.rs (preserve every PIN-9 line number when sbpf-vercrate is off)
    t = (root / FIELD).read_text()
    t = rep(
        t,
        "pub const P: u32 = 0x7fff_ffff;",
        '#[cfg(not(feature = "sbpf-vercrate"))] pub const P: u32 = 0x7fff_ffff;',
        f"{FIELD} P",
    )
    t = rep(
        t,
        "#[inline(always)]\nfn square_n(mut value: M31, count: usize) -> M31 {",
        '#[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\nfn square_n(mut value: M31, count: usize) -> M31 {',
        f"{FIELD} square_n",
    )
    t = rep(
        t,
        "    pub const ZERO: M31 = M31(0);\n    pub const ONE: M31 = M31(1);",
        '    #[cfg(not(feature = "sbpf-vercrate"))] pub const ZERO: M31 = M31(0);\n'
        '    #[cfg(not(feature = "sbpf-vercrate"))] pub const ONE: M31 = M31(1);',
        f"{FIELD} ZERO/ONE",
    )
    t = rep(
        t,
        '    #[cfg_attr(feature = "r0-r91-audit", inline(never))]\n'
        '    #[cfg_attr(not(feature = "r0-r91-audit"), inline(always))]\n'
        "    pub fn add(self, rhs: M31) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[cfg_attr(feature = "r0-r91-audit", inline(never))]\n'
        '    #[cfg_attr(not(feature = "r0-r91-audit"), inline(always))]\n'
        "    pub fn add(self, rhs: M31) -> M31 {",
        f"{FIELD} M31::add",
    )
    t = rep(
        t,
        '    #[cfg_attr(feature = "r0-r91-audit", inline(never))]\n'
        '    #[cfg_attr(not(feature = "r0-r91-audit"), inline(always))]\n'
        "    pub fn sub(self, rhs: M31) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[cfg_attr(feature = "r0-r91-audit", inline(never))]\n'
        '    #[cfg_attr(not(feature = "r0-r91-audit"), inline(always))]\n'
        "    pub fn sub(self, rhs: M31) -> M31 {",
        f"{FIELD} M31::sub",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn neg(self) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn neg(self) -> M31 {',
        f"{FIELD} M31::neg",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn mul(self, rhs: M31) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn mul(self, rhs: M31) -> M31 {',
        f"{FIELD} M31::mul",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn reduce_u62(value: u64) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn reduce_u62(value: u64) -> M31 {',
        f"{FIELD} M31::reduce_u62",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn reduce_u64(value: u64) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn reduce_u64(value: u64) -> M31 {',
        f"{FIELD} M31::reduce_u64",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn double(self) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn double(self) -> M31 {',
        f"{FIELD} M31::double",
    )
    t = rep(
        t,
        "    pub fn inv(self) -> M31 {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] pub fn inv(self) -> M31 {',
        f"{FIELD} M31::inv",
    )
    t = rep(
        t,
        "    pub fn from_le_bytes(bytes: [u8; 4]) -> Option<M31> {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] pub fn from_le_bytes(bytes: [u8; 4]) -> Option<M31> {',
        f"{FIELD} M31::from_le_bytes",
    )
    t = rep(
        t,
        "    pub fn to_le_bytes(self) -> [u8; 4] {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] pub fn to_le_bytes(self) -> [u8; 4] {',
        f"{FIELD} M31::to_le_bytes",
    )
    t = rep(
        t,
        '#[cfg(feature = "sbpf-mod64-fold")]\n#[inline(always)]\nfn reduce_u64(x: u64) -> u32 {',
        '#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]\n'
        "#[inline(always)]\nfn reduce_u64(x: u64) -> u32 {",
        f"{FIELD} foldpin reduce_u64",
    )
    out[FIELD] = t + FIELD_APPEND

    # crates/aspis-core/src/field/quintic.rs
    t = (root / QUINTIC).read_text()
    q_gates = [
        ("pub const P_U64: u64 = 2_147_483_647;", "P_U64"),
        ("pub const P_U32: u32 = 2_147_483_647;", "P_U32"),
        ("#[inline(always)]\npub const fn red1(x: u64) -> u32 {", "red1"),
        ("#[inline(always)]\npub const fn red_u64(x: u64) -> u32 {", "red_u64"),
        ("#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub struct Quintic(pub [u32; 5]);", "Quintic struct"),
        ("\nimpl Quintic {\n    pub const ZERO:", "Quintic impl"),
        ("#[derive(Clone, Copy)]\npub struct Prepared {", "Prepared struct"),
        ("\nimpl Prepared {\n    #[inline(always)]\n    pub fn new(value: Quintic) -> Self {", "Prepared impl"),
        ("#[inline(always)]\npub fn pack_base4(x: &[Quintic]) -> Quintic {", "pack_base4"),
        ("#[derive(Clone, Copy)]\npub struct DenseDot {", "DenseDot struct"),
        ("\nimpl DenseDot {", "DenseDot impl"),
        ("#[derive(Clone, Copy)]\npub struct ScalarDot {", "ScalarDot struct"),
        ("\nimpl ScalarDot {", "ScalarDot impl"),
        ("#[inline(always)]\npub fn m31_dot(x: &[Quintic], w: &[M31]) -> Quintic {", "m31_dot"),
        ("#[inline(always)]\npub fn sum_products3_prepared(x: &[Prepared; 3], y: &[Quintic; 3]) -> Quintic {", "sum_products3_prepared"),
        ("#[inline(always)]\npub fn sum_products2(x: [Quintic; 2], y: [Quintic; 2]) -> Quintic {", "sum_products2"),
        ("#[inline(always)]\npub fn sum_products3(x: [Quintic; 3], y: [Quintic; 3]) -> Quintic {", "sum_products3"),
        ("#[inline(always)]\npub fn sum_products4(x: [Quintic; 4], y: [Quintic; 4]) -> Quintic {", "sum_products4"),
        ("pub const FROB1: [[u64; 5]; 4] = [", "FROB1"),
        ("pub const FROB2: [[u64; 5]; 4] = [", "FROB2"),
        ("#[inline(always)]\npub fn frob_apply(a: Quintic, mat: &[[u64; 5]; 4]) -> Quintic {", "frob_apply"),
        ("#[inline(always)]\nfn m31_mul_fast(a: M31, b: M31) -> M31 {", "m31_mul_fast"),
        ("#[inline(always)]\nfn m31_sqn(mut a: M31, n: usize) -> M31 {", "m31_sqn"),
        ("#[inline(always)]\npub fn m31_inv(x: M31) -> M31 {", "m31_inv"),
        ("#[inline(never)]\npub fn inv_f(x: Quintic) -> Option<Quintic> {", "inv_f"),
        ("#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub struct QuinticCirclePoint {", "QuinticCirclePoint"),
        ("#[inline(always)]\npub fn double_x_f(x: Quintic) -> Quintic {", "double_x_f"),
        ("#[inline(never)]\npub fn circle_point_from_param_f(t: Quintic) -> Option<QuinticCirclePoint> {", "circle_point_from_param_f"),
        ("#[inline(always)]\npub fn ordinary_sample_f(block: &[u8; 32]) -> Quintic {", "ordinary_sample_f"),
        ("#[inline(never)]\npub fn gamma_sample_f(block: &[u8; 32]) -> Quintic {", "gamma_sample_f"),
    ]
    for old, label in q_gates:
        if old.startswith("\n"):
            new = '\n#[cfg(not(feature = "sbpf-vercrate"))] ' + old[1:]
        else:
            new = '#[cfg(not(feature = "sbpf-vercrate"))] ' + old
        t = rep(t, old, new, f"{QUINTIC} {label}")

    t = rep(
        t,
        '#[cfg(feature = "sbpf-mod64-fold")]\n#[inline(always)]\npub const fn fold_m31(x: u64) -> u64 {',
        '#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]\n'
        "#[inline(always)]\npub const fn fold_m31(x: u64) -> u64 {",
        f"{QUINTIC} foldpin fold_m31",
    )
    t = rep(
        t,
        '#[cfg(feature = "sbpf-mod64-fold")]\nimpl Quintic {',
        '#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]\nimpl Quintic {',
        f"{QUINTIC} foldpin Quintic impl",
    )
    t = rep(
        t,
        '#[cfg(feature = "sbpf-mod64-fold")]\nimpl Prepared {',
        '#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]\nimpl Prepared {',
        f"{QUINTIC} foldpin Prepared impl",
    )
    out[QUINTIC] = t + QUINTIC_APPEND

    # crates/aspis-core/src/field/decic.rs
    t = (root / DECIC).read_text()
    d_gates = [
        ("use super::quintic::{gamma_sample_f, inv_f, ordinary_sample_f, red1, DenseDot, Quintic as F, P_U64};", "imports"),
        ("#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]\npub struct Decic {", "Decic struct"),
        ("\nimpl Decic {", "Decic impl"),
        ("pub struct DenseDotGF {", "DenseDotGF struct"),
        ("\nimpl DenseDotGF {", "DenseDotGF impl"),
        ("\nimpl Default for DenseDotGF {", "DenseDotGF Default"),
        ("#[inline(always)]\npub fn ordinary_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {", "ordinary_sample_g"),
        ("#[inline(always)]\npub fn gamma_sample_g(block0: &[u8; 32], block1: &[u8; 32]) -> Decic {", "gamma_sample_g"),
    ]
    for old, label in d_gates:
        if old.startswith("\n"):
            new = '\n#[cfg(not(feature = "sbpf-vercrate"))] ' + old[1:]
        else:
            new = '#[cfg(not(feature = "sbpf-vercrate"))] ' + old
        t = rep(t, old, new, f"{DECIC} {label}")
    out[DECIC] = t + DECIC_APPEND

    # Cargo.lock (optional if present in tree)
    lock_p = root / CARGO_LOCK
    if lock_p.is_file():
        solmath_cargo_txt = None
        if solmath_src is not None and (solmath_src / "Cargo.toml").is_file():
            solmath_cargo_txt = (solmath_src / "Cargo.toml").read_text()
        elif (root / "crates/solmath-fields/Cargo.toml").is_file():
            solmath_cargo_txt = (root / "crates/solmath-fields/Cargo.toml").read_text()
        out[CARGO_LOCK] = patch_cargo_lock(lock_p.read_text(), solmath_cargo_txt)

    return out


def ensure_solmath_crate(root: Path, solmath_src: Path | None) -> None:
    dst = root / "crates/solmath-fields"
    if dst.is_dir():
        return
    if solmath_src is None or not solmath_src.is_dir():
        raise SystemExit(f"missing {dst} and no --solmath-src provided")
    shutil.copytree(
        solmath_src,
        dst,
        ignore=shutil.ignore_patterns("target", ".git", "bench", "proofs", "Cargo.lock"),
    )


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("src_root", type=Path)
    ap.add_argument("--solmath-src", type=Path, default=None, help="path to frozen crates/solmath-fields source")
    ap.add_argument("--check", action="store_true", help="verify anchors and print target digests without writing")
    args = ap.parse_args()
    patched = transform(args.src_root, args.solmath_src)
    if not args.check:
        ensure_solmath_crate(args.src_root, args.solmath_src)
    for rel, content in patched.items():
        digest = hashlib.sha256(content.encode("utf-8")).hexdigest()
        if not args.check:
            (args.src_root / rel).write_text(content)
        mode = "checked" if args.check else "patched"
        print(f"{mode}\t{digest}\t{rel}")


if __name__ == "__main__":
    main()
