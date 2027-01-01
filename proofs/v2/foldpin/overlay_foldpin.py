#!/usr/bin/env python3
"""FOLDPIN verifier-only overlay on top of the V2-PIN-9 source tree.

Enables FOLDSAVE components A (`fold_m31` via `% P_U64`), B (lazy reduction in
`Quintic::{mul, mul_add, square}`, `Prepared::{mul, mul_add}` and `lane_vals_f`)
and C (`aspis_core::field::reduce_u64` via `% P`) behind a default-off Cargo
feature `sbpf-mod64-fold` enabled only by `programs/r1-cost-probe`'s `aspis`
feature.

Every existing V2-PIN-9 item keeps its exact line and column positions by
placing `#[cfg(not(feature = "sbpf-mod64-fold"))]` on its existing attribute
line and appending the `#[cfg(feature = "sbpf-mod64-fold")]` definitions at the
end of each source file.  As a result, Pool, Registry, Upload, the host prover,
the CLI wallet, the browser WASM bundle, and the `AspisV2Pool`, `AspisV2Prover`
and `AspisV2Client` Charon/Aeneas translations compile identical code and keep
byte-identical hashes to V2-PIN-9.

usage: overlay_foldpin.py SRC_ROOT [--check]
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path

CORE_CARGO = "crates/aspis-core/Cargo.toml"
FIELD = "crates/aspis-core/src/field.rs"
QUINTIC = "crates/aspis-core/src/field/quintic.rs"
PROBE_CARGO = "crates/aspis-r1-cost-probe/Cargo.toml"
ONE_TX = "crates/aspis-r1-cost-probe/src/f5w24_one_tx.rs"
VERIFIER_CARGO = "programs/r1-cost-probe/Cargo.toml"

PIN9_SHA256: dict[str, set[str]] = {
    CORE_CARGO: {"28e57c02a83a796211845021e168d2170bd50c13dca60952fb180646f3061107"},
    FIELD: {"e5b23a8d8cee790bf736d2de1f40cb584c3a858bbaf5bcba7c870a70b5d67bc4"},
    QUINTIC: {"4223ba496de5aaeddcb3607ef761ad62b23f01fe867736320d7529e49aba6369"},
    PROBE_CARGO: {
        "b0d7c03ea1cbf55dcdc067d42dbc50adc788cbc1bc3ea097b79ac540d0b25bba",  # SBF/verifier tree
        "221a9d42a9c332722308a5a5c90b1811705f07e26908d2bd518e066bf55a0132",  # main/prover/extraction tree
    },
    ONE_TX: {
        "9a037dca30bcd58ae300103ba1908c558ffd830655a07c18d289c8f02435fe09",  # SBF/verifier tree
        "bdd20a3d79f77834e019c6ffa730745e68bffba8e1a7dbc4eee2862612218630",  # main/prover/extraction tree
    },
    VERIFIER_CARGO: {
        "f573f6cc03e05d502ee7140f5eff9f91e9aa243101faa9ab99df23ecd2c3b516",  # SBF/verifier tree (cdylib)
        "ef43dbadeff4e2e7a59ddd74bca55ac783f21fba0732fdac36b4fdcba64d7a03",  # main/extraction tree (cdylib+lib)
    },
}


def rep(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"{label}: expected 1 match, found {n}")
    return text.replace(old, new, 1)


# ---------------------------------------------------------------- Cargo.toml
CORE_CARGO_OLD = "v7-gamma-four-slot-block-audit = []\n"
CORE_CARGO_NEW = (
    "v7-gamma-four-slot-block-audit = []\n"
    "# Verifier-only sBPF v3 mod64 folds, lazy quintic/prepared reduction and M31 reduce_u64.\n"
    "# Enabled only by programs/r1-cost-probe (`aspis` feature); off for Pool, prover, CLI and WASM.\n"
    "sbpf-mod64-fold = []\n"
)

PROBE_CARGO_OLD = "program-build = []\n"
PROBE_CARGO_NEW = (
    "program-build = []\n"
    "# Verifier-only sBPF v3 mod64 folds and lazy lane_vals_f reduction (enabled only by programs/r1-cost-probe).\n"
    'sbpf-mod64-fold = ["aspis-core/sbpf-mod64-fold"]\n'
)

VERIFIER_CARGO_ASPIS_OLD = '    "fold-shared",\n]\n'
VERIFIER_CARGO_ASPIS_NEW = '    "fold-shared",\n    "sbpf-mod64-fold",\n]\n'

VERIFIER_CARGO_FEAT_OLD = 'fold-shared = ["aspis-r1-cost-probe/fold-shared"]\n'
VERIFIER_CARGO_FEAT_NEW = (
    'fold-shared = ["aspis-r1-cost-probe/fold-shared"]\n'
    '# Verifier-only sBPF v3 mod64 folds, lazy quintic/lane reduction and M31 reduce_u64.\n'
    'sbpf-mod64-fold = ["aspis-core/sbpf-mod64-fold", "aspis-r1-cost-probe/sbpf-mod64-fold"]\n'
)

# ---------------------------------------------------------------- field.rs (C)
FIELD_OLD = "#[inline(always)]\nfn reduce_u64(x: u64) -> u32 {"
FIELD_NEW = '#[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\nfn reduce_u64(x: u64) -> u32 {'
FIELD_APPEND = """
#[cfg(feature = "sbpf-mod64-fold")]
#[inline(always)]
fn reduce_u64(x: u64) -> u32 {
    (x % P as u64) as u32
}
"""

# ---------------------------------------------------------------- quintic.rs (A + B)
Q_FOLD_OLD = "#[inline(always)]\npub const fn fold_m31(x: u64) -> u64 {"
Q_FOLD_NEW = '#[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\npub const fn fold_m31(x: u64) -> u64 {'

Q_MUL_OLD = "    #[inline(always)]\n    pub fn mul(self, rhs: Self) -> Self {"
Q_MUL_NEW = '    #[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\n    pub fn mul(self, rhs: Self) -> Self {'

Q_MULADD_OLD = "    #[inline(always)]\n    pub fn mul_add(self, rhs: Self, add: Self) -> Self {"
Q_MULADD_NEW = '    #[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\n    pub fn mul_add(self, rhs: Self, add: Self) -> Self {'

Q_SQ_OLD = "    #[inline(always)]\n    pub fn square(self) -> Self {"
Q_SQ_NEW = '    #[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\n    pub fn square(self) -> Self {'

Q_PMULADD_OLD = "    #[inline(always)]\n    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {"
Q_PMULADD_NEW = '    #[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\n    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {'

Q_PMUL_OLD = "    #[inline(always)]\n    pub fn mul(&self, x: Quintic) -> Quintic {"
Q_PMUL_NEW = '    #[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(always)]\n    pub fn mul(&self, x: Quintic) -> Quintic {'

QUINTIC_APPEND = """
#[cfg(feature = "sbpf-mod64-fold")]
#[inline(always)]
pub const fn fold_m31(x: u64) -> u64 {
    x % P_U64
}

#[cfg(feature = "sbpf-mod64-fold")]
impl Quintic {
    /// Lazy product for canonical limbs (`<= p`): high limbs `c5..c8` are reduced to `< p`,
    /// giving `r0 <= p^2 + 6p`, `r1 <= 2p^2 + 7p`, `r2 <= 3p^2 + 7p`, `r3 <= 4p^2 + 7p < 2^64`
    /// and `r4 <= p^2 + 2p` (inner four-product sum reduced first).
    #[inline(always)]
    fn mul_lazy(self, rhs: Self) -> [u64; 5] {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;
        let b0 = rhs.0[0] as u64;
        let b1 = rhs.0[1] as u64;
        let b2 = rhs.0[2] as u64;
        let b3 = rhs.0[3] as u64;
        let b4 = rhs.0[4] as u64;
        let c5 = (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1) % P_U64;
        let c6 = (a2 * b4 + a3 * b3 + a4 * b2) % P_U64;
        let c7 = (a3 * b4 + a4 * b3) % P_U64;
        let c8 = (a4 * b4) % P_U64;
        [
            a0 * b0 + 6 * c5,
            a0 * b1 + a1 * b0 + c5 + 6 * c6,
            a0 * b2 + a1 * b1 + a2 * b0 + c6 + 6 * c7,
            a0 * b3 + a1 * b2 + a2 * b1 + a3 * b0 + c7 + 6 * c8,
            (a0 * b4 + a1 * b3 + a2 * b2 + a3 * b1) % P_U64 + a4 * b0 + c8,
        ]
    }

    #[inline(always)]
    pub fn mul(self, rhs: Self) -> Self {
        let r = self.mul_lazy(rhs);
        Self([red1(r[0]), red1(r[1]), red1(r[2]), red1(r[3]), red1(r[4])])
    }

    /// Fused multiply-add: with `add` canonical (`< p`), `r3 + add <= 4p^2 + 8p - 8 = 2^64 - 12 < 2^64`.
    #[inline(always)]
    pub fn mul_add(self, rhs: Self, add: Self) -> Self {
        let r = self.mul_lazy(rhs);
        Self([
            red1(r[0] + add.0[0] as u64),
            red1(r[1] + add.0[1] as u64),
            red1(r[2] + add.0[2] as u64),
            red1(r[3] + add.0[3] as u64),
            red1(r[4] + add.0[4] as u64),
        ])
    }

    /// Dedicated 15-multiplication squaring modulo X^5 - X - 6 with lazy reduction.
    #[inline(always)]
    pub fn square(self) -> Self {
        let a0 = self.0[0] as u64;
        let a1 = self.0[1] as u64;
        let a2 = self.0[2] as u64;
        let a3 = self.0[3] as u64;
        let a4 = self.0[4] as u64;

        let c5 = (2 * (a1 * a4 + a2 * a3)) % P_U64;
        let c6 = (2 * (a2 * a4) + a3 * a3) % P_U64;
        let c7 = (2 * (a3 * a4)) % P_U64;
        let c8 = (a4 * a4) % P_U64;

        let r0 = red1(a0 * a0 + 6 * c5);
        let r1 = red1(2 * (a0 * a1) + c5 + 6 * c6);
        let r2 = red1(2 * (a0 * a2) + a1 * a1 + c6 + 6 * c7);
        let r3 = red1(2 * (a0 * a3 + a1 * a2) + c7 + 6 * c8);
        let r4 = red1((2 * (a0 * a4 + a1 * a3)) % P_U64 + a2 * a2 + c8);
        Self([r0, r1, r2, r3, r4])
    }
}

#[cfg(feature = "sbpf-mod64-fold")]
impl Prepared {
    #[inline(always)]
    pub fn mul_add(&self, x: Quintic, add: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            (a0 * b0 as u64 + a1 * self.m4 as u64 + a2 * self.m3 as u64) % P_U64
                + a3 * self.m2 as u64 + a4 * self.m1 as u64
                + add.0[0] as u64,
        );
        let r1 = red1(
            (a0 * b1 as u64 + a1 * self.s0 as u64 + a2 * self.s3 as u64) % P_U64
                + a3 * self.s2 as u64 + a4 * self.s1 as u64
                + add.0[1] as u64,
        );
        let r2 = red1(
            (a0 * b2 as u64 + a1 * b1 as u64 + a2 * self.s0 as u64) % P_U64
                + a3 * self.s3 as u64 + a4 * self.s2 as u64
                + add.0[2] as u64,
        );
        let r3 = red1(
            (a0 * b3 as u64 + a1 * b2 as u64 + a2 * b1 as u64) % P_U64
                + a3 * self.s0 as u64 + a4 * self.s3 as u64
                + add.0[3] as u64,
        );
        let r4 = red1(
            (a0 * b4 as u64 + a1 * b3 as u64 + a2 * b2 as u64) % P_U64
                + a3 * b1 as u64 + a4 * self.s0 as u64
                + add.0[4] as u64,
        );
        Quintic([r0, r1, r2, r3, r4])
    }

    #[inline(always)]
    pub fn mul(&self, x: Quintic) -> Quintic {
        let a0 = x.0[0] as u64;
        let a1 = x.0[1] as u64;
        let a2 = x.0[2] as u64;
        let a3 = x.0[3] as u64;
        let a4 = x.0[4] as u64;
        let [b0, b1, b2, b3, b4] = self.value.0;
        let r0 = red1(
            (a0 * b0 as u64 + a1 * self.m4 as u64 + a2 * self.m3 as u64) % P_U64
                + a3 * self.m2 as u64 + a4 * self.m1 as u64,
        );
        let r1 = red1(
            (a0 * b1 as u64 + a1 * self.s0 as u64 + a2 * self.s3 as u64) % P_U64
                + a3 * self.s2 as u64 + a4 * self.s1 as u64,
        );
        let r2 = red1(
            (a0 * b2 as u64 + a1 * b1 as u64 + a2 * self.s0 as u64) % P_U64
                + a3 * self.s3 as u64 + a4 * self.s2 as u64,
        );
        let r3 = red1(
            (a0 * b3 as u64 + a1 * b2 as u64 + a2 * b1 as u64) % P_U64
                + a3 * self.s0 as u64 + a4 * self.s3 as u64,
        );
        let r4 = red1(
            (a0 * b4 as u64 + a1 * b3 as u64 + a2 * b2 as u64) % P_U64
                + a3 * b1 as u64 + a4 * self.s0 as u64,
        );
        Quintic([r0, r1, r2, r3, r4])
    }
}
"""

# ---------------------------------------------------------------- f5w24_one_tx.rs (B)
ONE_TX_OLD = "#[inline(never)]\nfn lane_vals_f<const STRIDE: usize>("
ONE_TX_NEW = '#[cfg(not(feature = "sbpf-mod64-fold"))] #[inline(never)]\nfn lane_vals_f<const STRIDE: usize>('
ONE_TX_APPEND = """
#[cfg(feature = "sbpf-mod64-fold")]
#[inline(never)]
fn lane_vals_f<const STRIDE: usize>(
    openings: &[u8],
    at: usize,
    circle: &[[F; QUERIES]; 4],
) -> [F; 4] {
    let mut m0 = [0u32; QUERIES];
    let mut m1 = [0u32; QUERIES];
    let mut m2 = [0u32; QUERIES];
    let mut m3 = [0u32; QUERIES];
    let count = openings.len() / OPENING_BYTES;
    let end = if count < QUERIES { count } else { QUERIES };
    for i in 0..end {
        let chunk = &openings[i * OPENING_BYTES..(i + 1) * OPENING_BYTES];
        let q = &chunk[at..at + 3 * STRIDE + 4];
        let v0 = u32::from_le_bytes([q[0], q[1], q[2], q[3]]) as u64;
        let v1 = u32::from_le_bytes([q[STRIDE], q[STRIDE + 1], q[STRIDE + 2], q[STRIDE + 3]]) as u64;
        let v2 = u32::from_le_bytes([q[2 * STRIDE], q[2 * STRIDE + 1], q[2 * STRIDE + 2], q[2 * STRIDE + 3]]) as u64;
        let v3 = u32::from_le_bytes([q[3 * STRIDE], q[3 * STRIDE + 1], q[3 * STRIDE + 2], q[3 * STRIDE + 3]]) as u64;
        let u = v0 + v1;
        let w = v2 + v3;
        let x = v0 + P_U64 - v1;
        let y = v3 + P_U64 - v2;
        m0[i] = fold_m31(u + w) as u32;
        m1[i] = fold_m31(x + y) as u32;
        m2[i] = fold_m31(u + 2 * P_U64 - w) as u32;
        m3[i] = fold_m31(x + 2 * P_U64 - y) as u32;
    }
    let ms = [m0, m1, m2, m3];
    let mut out = [F::ZERO; 4];
    let mut k = 0usize;
    while k < 4 {
        let ck = &circle[k];
        let mk = &ms[k];
        let (mut s0, mut s1, mut s2, mut s3, mut s4) = (0u64, 0u64, 0u64, 0u64, 0u64);
        const _: () = assert!(QUERIES == 21);
        for group in 0..5 {
            let mut j = 0usize;
            while j < 4 {
                let c = ck[group * 4 + j].0;
                let m = mk[group * 4 + j] as u64;
                s0 += c[0] as u64 * m;
                s1 += c[1] as u64 * m;
                s2 += c[2] as u64 * m;
                s3 += c[3] as u64 * m;
                s4 += c[4] as u64 * m;
                j += 1;
            }
            s0 %= P_U64;
            s1 %= P_U64;
            s2 %= P_U64;
            s3 %= P_U64;
            s4 %= P_U64;
        }
        {
            let c = ck[20].0;
            let m = mk[20] as u64;
            s0 += c[0] as u64 * m;
            s1 += c[1] as u64 * m;
            s2 += c[2] as u64 * m;
            s3 += c[3] as u64 * m;
            s4 += c[4] as u64 * m;
        }
        out[k] = F([
            red_u64(s0),
            red_u64(s1),
            red_u64(s2),
            red_u64(s3),
            red_u64(s4),
        ]);
        k += 1;
    }
    out
}
"""


def transform(root: Path) -> dict[str, str]:
    for rel, allowed in PIN9_SHA256.items():
        p = root / rel
        if not p.is_file():
            raise SystemExit(f"missing {rel} under {root}")
        got = hashlib.sha256(p.read_bytes()).hexdigest()
        if got not in allowed:
            exp = "/".join(sorted(x[:12] for x in allowed))
            raise SystemExit(f"{rel}: expected PIN-9 SHA-256 {exp}, got {got[:12]}")

    out: dict[str, str] = {}

    t = (root / CORE_CARGO).read_text()
    out[CORE_CARGO] = rep(t, CORE_CARGO_OLD, CORE_CARGO_NEW, CORE_CARGO)

    t = (root / PROBE_CARGO).read_text()
    out[PROBE_CARGO] = rep(t, PROBE_CARGO_OLD, PROBE_CARGO_NEW, PROBE_CARGO)

    t = (root / VERIFIER_CARGO).read_text()
    t = rep(t, VERIFIER_CARGO_ASPIS_OLD, VERIFIER_CARGO_ASPIS_NEW, f"{VERIFIER_CARGO} aspis")
    out[VERIFIER_CARGO] = rep(t, VERIFIER_CARGO_FEAT_OLD, VERIFIER_CARGO_FEAT_NEW, f"{VERIFIER_CARGO} feat")

    t = (root / FIELD).read_text()
    t = rep(t, FIELD_OLD, FIELD_NEW, f"{FIELD} reduce_u64")
    out[FIELD] = t + FIELD_APPEND

    t = (root / QUINTIC).read_text()
    t = rep(t, Q_FOLD_OLD, Q_FOLD_NEW, f"{QUINTIC} fold_m31")
    t = rep(t, Q_MUL_OLD, Q_MUL_NEW, f"{QUINTIC} Quintic::mul")
    t = rep(t, Q_MULADD_OLD, Q_MULADD_NEW, f"{QUINTIC} Quintic::mul_add")
    t = rep(t, Q_SQ_OLD, Q_SQ_NEW, f"{QUINTIC} Quintic::square")
    t = rep(t, Q_PMULADD_OLD, Q_PMULADD_NEW, f"{QUINTIC} Prepared::mul_add")
    t = rep(t, Q_PMUL_OLD, Q_PMUL_NEW, f"{QUINTIC} Prepared::mul")
    out[QUINTIC] = t + QUINTIC_APPEND

    t = (root / ONE_TX).read_text()
    t = rep(t, ONE_TX_OLD, ONE_TX_NEW, f"{ONE_TX} lane_vals_f")
    out[ONE_TX] = t + ONE_TX_APPEND

    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("src_root", type=Path)
    ap.add_argument("--check", action="store_true", help="verify anchors and print target digests without writing")
    args = ap.parse_args()
    patched = transform(args.src_root)
    for rel, content in patched.items():
        digest = hashlib.sha256(content.encode("utf-8")).hexdigest()
        if not args.check:
            (args.src_root / rel).write_text(content)
        mode = "checked" if args.check else "patched"
        print(f"{mode}\t{digest}\t{rel}")


if __name__ == "__main__":
    main()
