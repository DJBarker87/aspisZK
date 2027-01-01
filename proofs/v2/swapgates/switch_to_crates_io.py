#!/usr/bin/env python3
"""Switch a full-swap Pool source tree from the vendored path dependency
`solmath-fields = { path = "../../crates/solmath-fields" }` to a pinned
crates.io registry dependency (`solmath-fields = "=0.1.0"`) with its
`Cargo.lock` source and SHA-256 checksum.
"""
from __future__ import annotations

import argparse
from pathlib import Path
import re


OLD_CARGO_LINE = 'solmath-fields = { path = "../../crates/solmath-fields" }'
OLD_LOCK_BLOCKS = (
    (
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
        ']\n'
    ),
    (
        '[[package]]\n'
        'name = "solmath-fields"\n'
        'version = "0.1.0"\n'
        'dependencies = [\n'
        ' "p3-field",\n'
        ' "p3-mersenne-31",\n'
        ' "p3-symmetric",\n'
        ']\n'
    ),
)


def once(text: str, old: str, new: str, label: str) -> str:
    n = text.count(old)
    if n != 1:
        raise SystemExit(f"expected 1 match for {label}, found {n}")
    return text.replace(old, new, 1)


def switch(tree: Path, version: str, checksum: str) -> None:
    if not re.fullmatch(r"[0-9a-f]{64}", checksum):
        raise SystemExit(f"invalid SHA-256 checksum: {checksum}")

    cargo_toml = tree / "programs/aspis-pool/Cargo.toml"
    new_cargo_line = f'solmath-fields = "={version}"'
    cargo_toml.write_text(
        once(cargo_toml.read_text(), OLD_CARGO_LINE, new_cargo_line, "programs/aspis-pool/Cargo.toml")
    )

    cargo_lock = tree / "Cargo.lock"
    lock_text = cargo_lock.read_text()
    new_lock_block = (
        '[[package]]\n'
        'name = "solmath-fields"\n'
        f'version = "{version}"\n'
        'source = "registry+https://github.com/rust-lang/crates.io-index"\n'
        f'checksum = "{checksum}"\n'
    )
    matched = None
    for old_block in OLD_LOCK_BLOCKS:
        if old_block in lock_text:
            matched = old_block
            break
    if matched is None:
        raise SystemExit("expected 1 match for Cargo.lock solmath-fields block, found 0")
    lock_text = once(lock_text, matched, new_lock_block, "Cargo.lock solmath-fields block")
    # Drop path-only dev-dependencies of solmath-fields when switching to registry mode.
    for pkg in ("p3-baby-bear", "p3-koala-bear"):
        lock_text = re.sub(
            rf'\[\[package\]\]\nname = "{pkg}"\nversion = "0\.6\.1"\n.*?\n\]\n\n',
            "",
            lock_text,
            count=1,
            flags=re.S,
        )
    cargo_lock.write_text(lock_text)
    print(f"Switched {tree} to solmath-fields ={version} (checksum {checksum[:16]}...)")


def main() -> None:
    ap = argparse.ArgumentParser(description="Switch Pool tree from vendored solmath-fields to crates.io.")
    ap.add_argument("tree", type=Path)
    ap.add_argument("--version", default="0.1.0")
    ap.add_argument("--checksum", required=True, help="64-hex SHA-256 checksum of the published .crate tarball.")
    args = ap.parse_args()
    switch(args.tree, args.version, args.checksum)


if __name__ == "__main__":
    main()
