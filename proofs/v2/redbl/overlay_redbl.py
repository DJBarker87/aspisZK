#!/usr/bin/env python3
"""Candidate overlay for branchless modular reduction and OOD retry bound studies on V2-PIN-8.

Applies a selected variant cleanly to a copy of the V2-PIN-8 SBF-N verifier source tree
(reconstructed from base commit 43efee80665356da7e07ca4cbb9617f7f1f01cbc through V2-PIN-8).
Candidate study only: never modifies release bindings, Pool, Registry, or Upload sources.
"""
from __future__ import annotations

import argparse
from pathlib import Path

ORIG_RED1 = """/// Exact single-fold reduction for any `x < P * 2^31` (holds for all raw outputs < 500 * P).
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    let v = fold_m31(x);
    (if v >= P_U64 { v - P_U64 } else { v }) as u32
}"""

ORIG_RED_U64 = """/// Exact reduction for any `x: u64`.
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    let v = fold_m31(fold_m31(x));
    (if v >= P_U64 { v - P_U64 } else { v }) as u32
}"""

MASK_RED1 = """/// Branchless merged single-fold reduction for any `x < P * 2^31`.
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    ((x + ((x + (x >> 31u32) + 1) >> 31u32)) & P_U64) as u32
}"""

MASK_RED_U64 = """/// Branchless merged two-fold reduction for any `x: u64`.
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    let f = (x & P_U64) + (x >> 31u32);
    ((f + ((f + (f >> 31u32) + 1) >> 31u32)) & P_U64) as u32
}"""

MOD_RED1 = """/// Constant-instruction remainder reduction (`mod64` on sBPF v3) for any `x: u64`.
#[inline(always)]
pub const fn red1(x: u64) -> u32 {
    (x % P_U64) as u32
}"""

MOD_RED_U64 = """/// Constant-instruction remainder reduction (`mod64` on sBPF v3) for any `x: u64`.
#[inline(always)]
pub const fn red_u64(x: u64) -> u32 {
    (x % P_U64) as u32
}"""

VARIANTS: dict[str, tuple[str | None, str | None, int | None]] = {
    # name: (new_red_u64, new_red1, new_ood_max_attempts)
    "mask_u64": (MASK_RED_U64, None, None),
    "mask_both": (MASK_RED_U64, MASK_RED1, None),
    "mod_u64": (MOD_RED_U64, None, None),
    "mod_u64_ood2": (MOD_RED_U64, None, 2),
    "mod_u64_ood1": (MOD_RED_U64, None, 1),
    "mod_both": (MOD_RED_U64, MOD_RED1, None),
    "mod_both_ood2": (MOD_RED_U64, MOD_RED1, 2),
    "mod_both_ood1": (MOD_RED_U64, MOD_RED1, 1),
}


def replace_once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise ValueError(f"{label}: expected 1 match, found {n}")
    return text.replace(old, new, 1)


def apply_variant(root: Path, variant: str) -> list[Path]:
    if variant not in VARIANTS:
        raise ValueError(f"unknown variant {variant!r}; choose from {sorted(VARIANTS)}")
    new_u64, new_red1, new_ood = VARIANTS[variant]
    changed: list[Path] = []

    qpath = root / "crates/aspis-core/src/field/quintic.rs"
    qs = qpath.read_text()
    if new_u64 is not None:
        qs = replace_once(qs, ORIG_RED_U64, new_u64, "quintic.rs red_u64")
    if new_red1 is not None:
        qs = replace_once(qs, ORIG_RED1, new_red1, "quintic.rs red1")
    if new_u64 is not None or new_red1 is not None:
        qpath.write_text(qs)
        changed.append(qpath)

    if new_ood is not None:
        vpath = root / "crates/aspis-r1-cost-probe/src/f5w24_verify.rs"
        vs = vpath.read_text()
        vs = replace_once(
            vs,
            "pub const OOD_MAX_ATTEMPTS: u8 = 16;",
            f"pub const OOD_MAX_ATTEMPTS: u8 = {new_ood};",
            "f5w24_verify.rs OOD_MAX_ATTEMPTS",
        )
        vpath.write_text(vs)
        changed.append(vpath)

    return changed


def main() -> None:
    ap = argparse.ArgumentParser(description="Apply a REDBL candidate variant to a V2-PIN-8 source tree.")
    ap.add_argument("src_root", type=Path)
    ap.add_argument("variant", choices=sorted(VARIANTS))
    args = ap.parse_args()
    changed = apply_variant(args.src_root, args.variant)
    for p in changed:
        print(f"patched {p.relative_to(args.src_root)}")


if __name__ == "__main__":
    main()
