#!/usr/bin/env python3
"""Pool full-swap overlay on top of V2-PIN-9: routes `pair_forest_w24::permute24_pool`
to `solmath_fields::poseidon2::permute` via a local path dependency while keeping all
inputs, outputs, checks, and bindings bit-identical to V2-PIN-9.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re
import shutil
import sys


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"expected 1 match for {label}, found {n}")
    return text.replace(old, new, 1)


OLD_IMPORTS_M31 = "use aspis_core::field::{M31, P};"
NEW_IMPORTS_M31 = "use aspis_core::field::M31;"

OLD_IMPORTS_P24 = """use aspis_statement::poseidon24::{
    decode_digest24_canonical, digest24_canonical, encode_digest24_canonical, Digest24,
    EXTERNAL_FINAL_24, EXTERNAL_INITIAL_24, INTERNAL_24, INTERNAL_SHIFTS_24, PAIR_EMPTY_ROOTS_24,
    POSEIDON24_DIGEST_BYTES, POSEIDON24_RATE,
};"""

NEW_IMPORTS_P24 = """use aspis_statement::poseidon24::{
    decode_digest24_canonical, digest24_canonical, encode_digest24_canonical, Digest24,
    PAIR_EMPTY_ROOTS_24, POSEIDON24_DIGEST_BYTES, POSEIDON24_RATE,
};"""

OLD_PERMUTE_BLOCK = """#[inline]
fn sbox5_pool(x: M31) -> M31 {
    let x2 = x.mul(x);
    let x4 = x2.mul(x2);
    x4.mul(x)
}

#[inline]
fn external_linear_24_pool(st: &mut [M31; 24]) {
    let mut g = 0usize;
    while g < 6 {
        let s = 4 * g;
        let a = st[s].0 as u64;
        let b = st[s + 1].0 as u64;
        let c = st[s + 2].0 as u64;
        let d = st[s + 3].0 as u64;
        st[s] = M31::reduce_u62(2 * a + 3 * b + c + d);
        st[s + 1] = M31::reduce_u62(a + 2 * b + 3 * c + d);
        st[s + 2] = M31::reduce_u62(a + b + 2 * c + 3 * d);
        st[s + 3] = M31::reduce_u62(3 * a + b + c + 2 * d);
        g += 1;
    }
    let mut col = 0usize;
    while col < 4 {
        let sum = st[col].0 as u64
            + st[4 + col].0 as u64
            + st[8 + col].0 as u64
            + st[12 + col].0 as u64
            + st[16 + col].0 as u64
            + st[20 + col].0 as u64;
        st[col] = M31::reduce_u62(st[col].0 as u64 + sum);
        st[4 + col] = M31::reduce_u62(st[4 + col].0 as u64 + sum);
        st[8 + col] = M31::reduce_u62(st[8 + col].0 as u64 + sum);
        st[12 + col] = M31::reduce_u62(st[12 + col].0 as u64 + sum);
        st[16 + col] = M31::reduce_u62(st[16 + col].0 as u64 + sum);
        st[20 + col] = M31::reduce_u62(st[20 + col].0 as u64 + sum);
        col += 1;
    }
}

#[inline]
fn internal_linear_24_pool(st: &mut [M31; 24]) {
    let mut sum = 0u64;
    let mut i = 0usize;
    while i < 24 {
        sum += st[i].0 as u64;
        i += 1;
    }
    let s0 = st[0].0 as u64;
    let p_u64 = P as u64;
    st[0] = M31::reduce_u62(sum + 2 * p_u64 - 2 * s0);
    let mut lane = 1usize;
    while lane < 24 {
        let sh = u32::from(INTERNAL_SHIFTS_24[lane - 1]);
        st[lane] = M31::reduce_u62(sum + ((st[lane].0 as u64) << sh));
        lane += 1;
    }
}

#[inline]
fn full_round_24_pool(st: &mut [M31; 24], rc: &[u32; 24]) {
    let mut i = 0usize;
    while i < 24 {
        st[i] = sbox5_pool(st[i].add(M31(rc[i])));
        i += 1;
    }
    external_linear_24_pool(st);
}

#[inline]
fn internal_round_24_pool(st: &mut [M31; 24], rc: u32) {
    st[0] = sbox5_pool(st[0].add(M31(rc)));
    internal_linear_24_pool(st);
}

#[inline(never)]
fn permute24_pool(st: &mut [M31; 24]) {
    external_linear_24_pool(st);
    let mut r = 0usize;
    while r < 4 {
        full_round_24_pool(st, &EXTERNAL_INITIAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 22 {
        internal_round_24_pool(st, INTERNAL_24[r]);
        r += 1;
    }
    let mut r = 0usize;
    while r < 4 {
        full_round_24_pool(st, &EXTERNAL_FINAL_24[r]);
        r += 1;
    }
}"""

NEW_PERMUTE_BLOCK = """#[inline(never)]
fn permute24_pool(st: &mut [M31; 24]) {
    let mut tmp = [solmath_fields::M31::ZERO; 24];
    let mut i = 0usize;
    while i < 24 {
        tmp[i] = solmath_fields::M31::reduce(st[i].0 as u64);
        i = i.wrapping_add(1);
    }
    solmath_fields::poseidon2::permute(&mut tmp);
    let mut i = 0usize;
    while i < 24 {
        st[i] = M31(tmp[i].get());
        i = i.wrapping_add(1);
    }
}"""

OLD_POOL_DEPS = """[dependencies]
aspis-core.workspace = true
aspis-statement = { workspace = true, features = ["pool-v1-kernel"] }
solana-program.workspace = true
solana-sdk-ids = "2.2.1"
"""

NEW_POOL_DEPS = """[dependencies]
aspis-core.workspace = true
aspis-statement = { workspace = true, features = ["pool-v1-kernel"] }
solana-program.workspace = true
solana-sdk-ids = "2.2.1"
solmath-fields = { path = "../../crates/solmath-fields" }
"""


def patch_pool_cargo_toml(root: Path) -> Path:
    p = root / "programs/aspis-pool/Cargo.toml"
    s = p.read_text()
    p.write_text(once(s, OLD_POOL_DEPS, NEW_POOL_DEPS, "programs/aspis-pool/Cargo.toml"))
    return p


def patch_pair_forest_w24(root: Path) -> Path:
    p = root / "programs/aspis-pool/src/pair_forest_w24.rs"
    s = p.read_text()
    s = once(s, OLD_IMPORTS_M31, NEW_IMPORTS_M31, "pair_forest_w24 M31 import")
    s = once(s, OLD_IMPORTS_P24, NEW_IMPORTS_P24, "pair_forest_w24 poseidon24 imports")
    s = once(s, OLD_PERMUTE_BLOCK, NEW_PERMUTE_BLOCK, "pair_forest_w24 permute24_pool")
    p.write_text(s)
    return p


def patch_cargo_lock(root: Path) -> Path:
    p = root / "Cargo.lock"
    s = p.read_text()
    # 1. Add "solmath-fields" to aspis-pool dependencies (sorted alphabetically).
    m = re.search(
        r'(\[\[package\]\]\nname = "aspis-pool"\nversion = "[^"]+"\ndependencies = \[\n)(.*?)(\n\])',
        s,
        flags=re.S,
    )
    if not m:
        raise SystemExit("aspis-pool package block not found in Cargo.lock")
    deps = [line for line in m.group(2).splitlines() if line.strip()]
    if ' "solmath-fields",' not in deps:
        deps.append(' "solmath-fields",')
        deps.sort()
    s = s[: m.start(2)] + "\n".join(deps) + s[m.end(2) :]

    # 2. Insert [[package]] entries for p3-baby-bear, p3-koala-bear, and solmath-fields
    #    in sorted order by name.  Cargo records a path package's dev-dependencies in its
    #    lock entry; without these entries `--locked` (SBF build / Charon) refuses to run.
    def insert_pkg(lock_text: str, pkg_name: str, pkg_block: str) -> str:
        if f'name = "{pkg_name}"\n' in lock_text:
            return lock_text
        for m2 in re.finditer(r'\[\[package\]\]\nname = "([^"]+)"\n', lock_text):
            if m2.group(1) > pkg_name:
                return lock_text[: m2.start()] + pkg_block + lock_text[m2.start() :]
        return lock_text.rstrip() + "\n\n" + pkg_block.rstrip() + "\n"

    for dev in ("p3-challenger", "p3-field", "p3-mds", "p3-mersenne-31", "p3-monty-31", "p3-poseidon1", "p3-poseidon2", "p3-symmetric"):
        if s.count(f'name = "{dev}"\nversion = "0.6.1"\n') != 1:
            raise SystemExit(f"expected exactly one locked {dev} 0.6.1")
    if s.count('name = "rand"\nversion = "0.10.2"\n') != 1:
        raise SystemExit("expected exactly one locked rand 0.10.2")

    s = insert_pkg(
        s,
        "p3-baby-bear",
        (
            '[[package]]\nname = "p3-baby-bear"\nversion = "0.6.1"\n'
            'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
            'checksum = "675a4529a10df3f0ba8545918497e51588ca2357e1ffb6a680b2f355d37a059b"\n'
            'dependencies = [\n'
            ' "p3-challenger",\n "p3-field",\n "p3-mds",\n "p3-monty-31",\n'
            ' "p3-poseidon1",\n "p3-poseidon2",\n "p3-symmetric",\n "rand 0.10.2",\n'
            ']\n\n'
        ),
    )
    s = insert_pkg(
        s,
        "p3-koala-bear",
        (
            '[[package]]\nname = "p3-koala-bear"\nversion = "0.6.1"\n'
            'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
            'checksum = "ece8de9ff98a07085266a7ff5ec54e768ab87309150bb90d8408f544bc1c6e19"\n'
            'dependencies = [\n'
            ' "p3-challenger",\n "p3-field",\n "p3-mds",\n "p3-monty-31",\n'
            ' "p3-poseidon1",\n "p3-poseidon2",\n "p3-symmetric",\n "rand 0.10.2",\n'
            ']\n\n'
        ),
    )
    s = insert_pkg(
        s,
        "solmath-fields",
        (
            '[[package]]\nname = "solmath-fields"\nversion = "0.1.0"\ndependencies = [\n'
            ' "p3-baby-bear",\n "p3-field",\n "p3-koala-bear",\n'
            ' "p3-mersenne-31",\n "p3-poseidon2",\n "p3-symmetric",\n]\n\n'
        ),
    )
    p.write_text(s)
    return p


def ensure_solmath_crate(root: Path, solmath_src: Path | None) -> None:
    dst = root / "crates/solmath-fields"
    if dst.is_dir():
        return
    if solmath_src is None or not solmath_src.is_dir():
        raise SystemExit(
            f"missing {dst} and no --solmath-src provided"
        )
    shutil.copytree(
        solmath_src,
        dst,
        ignore=shutil.ignore_patterns("target", ".git", "bench", "proofs", "Cargo.lock"),
    )


def apply(root: Path, solmath_src: Path | None = None) -> list[Path]:
    ensure_solmath_crate(root, solmath_src)
    changed = [
        patch_pool_cargo_toml(root),
        patch_pair_forest_w24(root),
        patch_cargo_lock(root),
    ]
    for path in changed:
        print(sha256(path.read_bytes()).hexdigest(), "", path.relative_to(root).as_posix())
    return changed


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Apply Pool Poseidon2 full-swap overlay on top of a V2-PIN-9 source tree."
    )
    ap.add_argument("tree", type=Path)
    ap.add_argument("--solmath-src", type=Path, default=None)
    args = ap.parse_args()
    apply(args.tree, solmath_src=args.solmath_src)


if __name__ == "__main__":
    main()
