#!/usr/bin/env python3
"""VERCRATE verifier-only overlay on top of the FOLDPIN (V2-PIN-9 + overlay_foldpin.py) tree.

Routes the measured CU-winning verifier field operations in `aspis-core` to the
frozen `solmath-fields` 0.1.0 crate behind an opt-in Cargo feature `sbpf-vercrate`
enabled only by `programs/r1-cost-probe`'s `aspis` feature:

  - `M31::{add, sub, neg, reduce_u64}` -> `solmath_fields::M31::{add, sub, neg, reduce}`
  - `Quintic::add_m31`, `inv_f`, `circle_point_from_param_f` -> `solmath_fields::quintic`
  - `Prepared::{new, mul, mul_add}` -> `solmath_fields::quintic::Prepared`
  - `Decic::{mul, mul_add, square, try_inv}` -> `solmath_fields::Decic`

All other operations (`Quintic::{add, sub, neg, mul, mul_add, square, mul_m31}`,
`DenseDot`, `ScalarDot`, `pack_base4`, and `f5w24_one_tx::lane_vals_f`) stay on
their FOLDPIN implementations, which measured equal or faster in combination on
sBPF v3.  Pool, Registry, Upload, the host prover, the CLI wallet and the browser
WASM target do not enable `sbpf-vercrate` and remain byte-identical to V2-PIN-9.

usage: overlay_vercrate.py SRC_ROOT [--solmath-src PATH] [--check]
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

P3_BABY_BEAR_BLOCK = (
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

P3_KOALA_BEAR_BLOCK = (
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

SOLMATH_FIELDS_BLOCK = (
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


def patch_cargo_lock(lock_text: str) -> str:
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
    lock_text = insert_pkg_sorted(lock_text, "p3-baby-bear", P3_BABY_BEAR_BLOCK)
    lock_text = insert_pkg_sorted(lock_text, "p3-koala-bear", P3_KOALA_BEAR_BLOCK)
    lock_text = insert_pkg_sorted(lock_text, "solmath-fields", SOLMATH_FIELDS_BLOCK)
    return lock_text


# ---------------------------------------------------------------- field.rs
FIELD_ADD_OLD = (
    "            let s = self.0 + rhs.0;\n"
    "            M31(if s >= P { s - P } else { s })"
)
FIELD_ADD_NEW = (
    '            #[cfg(not(feature = "sbpf-vercrate"))]\n'
    "            {\n"
    "                let s = self.0 + rhs.0;\n"
    "                M31(if s >= P { s - P } else { s })\n"
    "            }\n"
    '            #[cfg(feature = "sbpf-vercrate")]\n'
    "            {\n"
    "                let a = solmath_fields::M31::reduce(self.0 as u64);\n"
    "                let b = solmath_fields::M31::reduce(rhs.0 as u64);\n"
    "                M31(a.add(b).get())\n"
    "            }"
)

FIELD_SUB_OLD = (
    "            let s = self.0 + P - rhs.0;\n"
    "            M31(if s >= P { s - P } else { s })"
)
FIELD_SUB_NEW = (
    '            #[cfg(not(feature = "sbpf-vercrate"))]\n'
    "            {\n"
    "                let s = self.0 + P - rhs.0;\n"
    "                M31(if s >= P { s - P } else { s })\n"
    "            }\n"
    '            #[cfg(feature = "sbpf-vercrate")]\n'
    "            {\n"
    "                let a = solmath_fields::M31::reduce(self.0 as u64);\n"
    "                let b = solmath_fields::M31::reduce(rhs.0 as u64);\n"
    "                M31(a.sub(b).get())\n"
    "            }"
)

FIELD_NEG_OLD = (
    "        if self.0 == 0 {\n"
    "            M31(0)\n"
    "        } else {\n"
    "            M31(P - self.0)\n"
    "        }"
)
FIELD_NEG_NEW = (
    '        #[cfg(not(feature = "sbpf-vercrate"))]\n'
    "        {\n"
    "            if self.0 == 0 {\n"
    "                M31(0)\n"
    "            } else {\n"
    "                M31(P - self.0)\n"
    "            }\n"
    "        }\n"
    '        #[cfg(feature = "sbpf-vercrate")]\n'
    "        {\n"
    "            let a = solmath_fields::M31::reduce(self.0 as u64);\n"
    "            M31(a.neg().get())\n"
    "        }"
)

FIELD_RED_OLD = (
    '#[cfg(feature = "sbpf-mod64-fold")]\n'
    "#[inline(always)]\n"
    "fn reduce_u64(x: u64) -> u32 {\n"
    "    (x % P as u64) as u32\n"
    "}"
)
FIELD_RED_NEW = (
    '#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]\n'
    "#[inline(always)]\n"
    "fn reduce_u64(x: u64) -> u32 {\n"
    "    (x % P as u64) as u32\n"
    "}\n\n"
    '#[cfg(feature = "sbpf-vercrate")]\n'
    "#[inline(always)]\n"
    "fn reduce_u64(x: u64) -> u32 {\n"
    "    solmath_fields::M31::reduce(x).get()\n"
    "}"
)

# ---------------------------------------------------------------- quintic.rs
QUINTIC_APPEND = """
#[cfg(feature = "sbpf-vercrate")]
impl Quintic {
    #[inline(always)]
    pub fn add_m31(self, c: u32) -> Self {
        Self(solmath_fields::Quintic(self.0).add_m31(c).0)
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[derive(Clone, Copy)]
pub struct Prepared {
    pub value: Quintic,
    inner: solmath_fields::quintic::Prepared,
}

#[cfg(feature = "sbpf-vercrate")]
impl Prepared {
    #[inline(always)]
    pub fn new(value: Quintic) -> Self {
        Self {
            value,
            inner: solmath_fields::quintic::Prepared::new(solmath_fields::Quintic(value.0)),
        }
    }

    #[inline(always)]
    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {
        Quintic(
            self.inner
                .mul_add(solmath_fields::Quintic(x.0), solmath_fields::Quintic(add.0))
                .0,
        )
    }

    #[inline(always)]
    pub fn mul(&self, x: Quintic) -> Quintic {
        Quintic(self.inner.mul(solmath_fields::Quintic(x.0)).0)
    }
}

#[cfg(feature = "sbpf-vercrate")]
#[inline(always)]
pub fn inv_f(x: Quintic) -> Option<Quintic> {
    match solmath_fields::Quintic(x.0).try_inv() {
        Some(v) => Some(Quintic(v.0)),
        None => None,
    }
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
"""

# ---------------------------------------------------------------- decic.rs
DECIC_APPEND = """
#[cfg(feature = "sbpf-vercrate")]
impl Decic {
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
"""


def transform(root: Path) -> dict[str, str]:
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
        "# Verifier-only delegation of winning M31/Quintic/Decic ops to solmath-fields.\n"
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

    # crates/aspis-core/src/field.rs
    t = (root / FIELD).read_text()
    t = rep(t, FIELD_ADD_OLD, FIELD_ADD_NEW, f"{FIELD} M31::add")
    t = rep(t, FIELD_SUB_OLD, FIELD_SUB_NEW, f"{FIELD} M31::sub")
    t = rep(t, FIELD_NEG_OLD, FIELD_NEG_NEW, f"{FIELD} M31::neg")
    t = rep(t, FIELD_RED_OLD, FIELD_RED_NEW, f"{FIELD} reduce_u64")
    out[FIELD] = t

    # crates/aspis-core/src/field/quintic.rs
    t = (root / QUINTIC).read_text()
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn add_m31(self, c: u32) -> Self {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn add_m31(self, c: u32) -> Self {',
        f"{QUINTIC} add_m31",
    )
    t = rep(
        t,
        "#[derive(Clone, Copy)]\npub struct Prepared {",
        '#[cfg(not(feature = "sbpf-vercrate"))] #[derive(Clone, Copy)]\npub struct Prepared {',
        f"{QUINTIC} Prepared struct",
    )
    t = rep(
        t,
        "\nimpl Prepared {\n    #[inline(always)]\n    pub fn new(value: Quintic) -> Self {",
        '\n#[cfg(not(feature = "sbpf-vercrate"))]\nimpl Prepared {\n    #[inline(always)]\n    pub fn new(value: Quintic) -> Self {',
        f"{QUINTIC} Prepared impl1",
    )
    t = rep(
        t,
        '#[cfg(feature = "sbpf-mod64-fold")]\nimpl Prepared {',
        '#[cfg(all(feature = "sbpf-mod64-fold", not(feature = "sbpf-vercrate")))]\nimpl Prepared {',
        f"{QUINTIC} Prepared impl2",
    )
    t = rep(
        t,
        "#[inline(never)]\npub fn inv_f(x: Quintic) -> Option<Quintic> {",
        '#[cfg(not(feature = "sbpf-vercrate"))] #[inline(never)]\npub fn inv_f(x: Quintic) -> Option<Quintic> {',
        f"{QUINTIC} inv_f",
    )
    t = rep(
        t,
        "#[inline(never)]\npub fn circle_point_from_param_f(t: Quintic) -> Option<QuinticCirclePoint> {",
        '#[cfg(not(feature = "sbpf-vercrate"))] #[inline(never)]\npub fn circle_point_from_param_f(t: Quintic) -> Option<QuinticCirclePoint> {',
        f"{QUINTIC} circle_point_from_param_f",
    )
    out[QUINTIC] = t + QUINTIC_APPEND

    # crates/aspis-core/src/field/decic.rs
    t = (root / DECIC).read_text()
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn mul(self, rhs: Self) -> Self {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn mul(self, rhs: Self) -> Self {',
        f"{DECIC} Decic::mul",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn mul_add(self, rhs: Self, add: Self) -> Self {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn mul_add(self, rhs: Self, add: Self) -> Self {',
        f"{DECIC} Decic::mul_add",
    )
    t = rep(
        t,
        "    #[inline(always)]\n    pub fn square(self) -> Self {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(always)]\n    pub fn square(self) -> Self {',
        f"{DECIC} Decic::square",
    )
    t = rep(
        t,
        "    #[inline(never)]\n    pub fn try_inv(self) -> Option<Self> {",
        '    #[cfg(not(feature = "sbpf-vercrate"))] #[inline(never)]\n    pub fn try_inv(self) -> Option<Self> {',
        f"{DECIC} Decic::try_inv",
    )
    out[DECIC] = t + DECIC_APPEND

    # Cargo.lock (optional if present in tree)
    lock_p = root / CARGO_LOCK
    if lock_p.is_file():
        out[CARGO_LOCK] = patch_cargo_lock(lock_p.read_text())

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
    patched = transform(args.src_root)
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
