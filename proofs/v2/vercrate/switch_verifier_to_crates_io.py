#!/usr/bin/env python3
"""Switch a vercrate_full (or stacked PIN-10 Pool+Verifier) source tree from the
vendored path dependency `crates/solmath-fields` to a pinned crates.io registry
dependency (`solmath-fields = "=0.1.0"`) with its `Cargo.lock` source and SHA-256
checksum.

Handles both standalone verifier trees (`crates/aspis-core/Cargo.toml`) and
stacked Pool+Verifier trees (also updating `programs/aspis-pool/Cargo.toml` when
present).
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re

CORE_OLD = (
    'solmath-fields = { path = "../solmath-fields", default-features = false, '
    'features = ["m31"], optional = true }'
)
POOL_OLD = 'solmath-fields = { path = "../../crates/solmath-fields" }'


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"expected 1 match for {label}, found {n}")
    return text.replace(old, new, 1)


def patch_lock_to_registry(lock_text: str, version: str, checksum: str) -> str:
    # Replace existing [[package]] block for solmath-fields (path entry with optional
    # dev-dependencies) with the zero-dependency crates.io registry entry.
    new_block = (
        '[[package]]\n'
        'name = "solmath-fields"\n'
        f'version = "{version}"\n'
        'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
        f'checksum = "{checksum}"\n'
    )
    pat = re.compile(
        r'\[\[package\]\]\nname = "solmath-fields"\nversion = "[^"]+"\n(?:dependencies = \[\n.*?\n\]\n)?',
        flags=re.S,
    )
    m = pat.search(lock_text)
    if m:
        lock_text = lock_text[: m.start()] + new_block + lock_text[m.end() :]
    else:
        # Insert in alphabetical order if not yet present in Cargo.lock.
        inserted = False
        for m2 in re.finditer(r'\[\[package\]\]\nname = "([^"]+)"\n', lock_text):
            if m2.group(1) > "solmath-fields":
                lock_text = lock_text[: m2.start()] + new_block + "\n" + lock_text[m2.start() :]
                inserted = True
                break
        if not inserted:
            lock_text = lock_text.rstrip() + "\n\n" + new_block

    # Drop path-only dev-dependencies of solmath-fields (0.6.1 or 0.8.0) when unused.
    for pkg in ("p3-baby-bear", "p3-koala-bear"):
        lock_text = re.sub(
            rf'\[\[package\]\]\nname = "{pkg}"\nversion = "(?:0\.6\.1|0\.8\.0)"\n.*?\n\]\n\n',
            "",
            lock_text,
            count=1,
            flags=re.S,
        )
    # Drop 0.8.0-only dev-dependency packages introduced solely by solmath-fields 0.1.0 path mode.
    for pkg in (
        "p3-dft",
        "p3-field",
        "p3-matrix",
        "p3-maybe-rayon",
        "p3-mds",
        "p3-mersenne-31",
        "p3-monty-31",
        "p3-poseidon1",
        "p3-poseidon2",
        "p3-symmetric",
        "p3-util",
    ):
        lock_text = re.sub(
            rf'\[\[package\]\]\nname = "{pkg}"\nversion = "0\.8\.0"\n.*?(?=\n\[\[package\]\]|\Z)\n*',
            "",
            lock_text,
            count=1,
            flags=re.S,
        )
    for pkg, ver in (("itertools", "0.15.0"), ("num-bigint", "0.5.1")):
        lock_text = re.sub(
            rf'\[\[package\]\]\nname = "{pkg}"\nversion = "{re.escape(ver)}"\n.*?(?=\n\[\[package\]\]|\Z)\n*',
            "",
            lock_text,
            count=1,
            flags=re.S,
        )
    # If p3 0.8.0 and num-bigint 0.5.1 were removed, disambiguated 0.6.1 / 0.4.7 references
    # become unique again; normalize them so `cargo --locked` sees the exact canonical lockfile.
    if 'name = "num-bigint"\nversion = "0.5.1"\n' not in lock_text:
        lock_text = lock_text.replace(' "num-bigint 0.4.7",', ' "num-bigint",')
    for pkg in (
        "p3-dft",
        "p3-field",
        "p3-matrix",
        "p3-maybe-rayon",
        "p3-mds",
        "p3-mersenne-31",
        "p3-monty-31",
        "p3-poseidon1",
        "p3-poseidon2",
        "p3-symmetric",
        "p3-util",
    ):
        if f'name = "{pkg}"\nversion = "0.8.0"\n' not in lock_text:
            lock_text = lock_text.replace(f' "{pkg} 0.6.1",', f' "{pkg}",')
    return lock_text


def switch(tree: Path, version: str, checksum: str) -> None:
    if not re.fullmatch(r"[0-9a-f]{64}", checksum):
        raise SystemExit(f"invalid SHA-256 checksum: {checksum}")

    core_cargo = tree / "crates/aspis-core/Cargo.toml"
    core_new = (
        f'solmath-fields = {{ version = "={version}", default-features = false, '
        'features = ["m31"], optional = true }'
    )
    core_cargo.write_text(
        once(core_cargo.read_text(), CORE_OLD, core_new, "crates/aspis-core/Cargo.toml")
    )

    pool_cargo = tree / "programs/aspis-pool/Cargo.toml"
    if pool_cargo.is_file():
        pool_txt = pool_cargo.read_text()
        if POOL_OLD in pool_txt:
            pool_cargo.write_text(
                once(pool_txt, POOL_OLD, f'solmath-fields = "={version}"', "programs/aspis-pool/Cargo.toml")
            )

    cargo_lock = tree / "Cargo.lock"
    if cargo_lock.is_file():
        cargo_lock.write_text(patch_lock_to_registry(cargo_lock.read_text(), version, checksum))
    print(f"Switched {tree} to solmath-fields ={version} (checksum {checksum[:16]}...)")


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("tree", type=Path)
    ap.add_argument("--version", default="0.1.0")
    ap.add_argument("--checksum", required=True, help="64-hex SHA-256 checksum of the published .crate tarball.")
    args = ap.parse_args()
    switch(args.tree, args.version, args.checksum)


if __name__ == "__main__":
    main()
