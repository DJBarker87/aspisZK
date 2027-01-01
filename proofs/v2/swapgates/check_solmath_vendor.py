#!/usr/bin/env python3
"""Verify the vendored crates/solmath-fields copy against its pinned source manifest
and optionally compare it byte-for-byte against an upstream solmath-fields checkout.
"""
from __future__ import annotations

import argparse
import hashlib
from pathlib import Path
import sys

RECORDED_COMMIT = "a32d0b97f0bc32af3c86b34d126f6ed4a40c2089"
PUB_PREFIXES = ("src/", "tests/")
PUB_EXACT = {"Cargo.toml", "README.md", "LICENSE-APACHE", "LICENSE-MIT"}


def is_published_file(rel: str) -> bool:
    return rel in PUB_EXACT or rel.startswith(PUB_PREFIXES)


def hash_tree(root: Path, published_only: bool = False) -> tuple[dict[str, str], str]:
    entries: dict[str, str] = {}
    for p in sorted(root.rglob("*")):
        if not p.is_file():
            continue
        rel = p.relative_to(root).as_posix()
        if rel.startswith((".git/", "target/", "bench/runner/target/", "bench/program/target/")):
            continue
        if published_only and not is_published_file(rel):
            continue
        entries[rel] = hashlib.sha256(p.read_bytes()).hexdigest()
    digest_blob = "\n".join(f"{entries[k]}  {k}" for k in sorted(entries)) + "\n"
    return entries, hashlib.sha256(digest_blob.encode()).hexdigest()


def load_manifest(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in path.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        h, rel = line.split(None, 1)
        out[rel.strip()] = h
    return out


def main() -> int:
    here = Path(__file__).resolve().parent
    repo_root = here.parent.parent.parent
    ap = argparse.ArgumentParser(description="Verify vendored crates/solmath-fields source hash.")
    ap.add_argument(
        "--vendor-dir",
        type=Path,
        default=repo_root / "crates/solmath-fields",
        help="Path to vendored solmath-fields crate inside the Aspis repository.",
    )
    ap.add_argument(
        "--manifest",
        type=Path,
        default=here / "solmath-fields-vendor.sha256",
        help="Pinned per-file SHA-256 manifest.",
    )
    ap.add_argument(
        "--upstream",
        type=Path,
        default=None,
        help="Optional upstream solmath-fields directory to compare byte-for-byte.",
    )
    ap.add_argument(
        "--published-only",
        action="store_true",
        help="Compare only the Cargo.toml include subset (Cargo.toml, README.md, LICENSE-*, src/**, tests/**).",
    )
    args = ap.parse_args()

    expected = load_manifest(args.manifest)
    if args.published_only:
        expected = {k: v for k, v in expected.items() if is_published_file(k)}

    actual, actual_tree_sha = hash_tree(args.vendor_dir, published_only=args.published_only)
    exp_blob = "\n".join(f"{expected[k]}  {k}" for k in sorted(expected)) + "\n"
    exp_tree_sha = hashlib.sha256(exp_blob.encode()).hexdigest()

    missing = sorted(set(expected) - set(actual))
    extra = sorted(set(actual) - set(expected))
    changed = sorted(k for k in set(expected) & set(actual) if expected[k] != actual[k])

    if missing or extra or changed:
        print("FAIL: vendored solmath-fields mismatch against pinned manifest", file=sys.stderr)
        for k in missing:
            print(f"  missing: {k}", file=sys.stderr)
        for k in extra:
            print(f"  extra:   {k}", file=sys.stderr)
        for k in changed:
            print(f"  changed: {k} expected={expected[k]} actual={actual[k]}", file=sys.stderr)
        return 1

    scope = "published-subset" if args.published_only else "full-vendored"
    print(
        f"OK ({scope}): {len(actual)} files match pinned commit {RECORDED_COMMIT[:11]} "
        f"(tree SHA-256 {exp_tree_sha})"
    )

    if args.upstream is not None:
        up_entries, up_sha = hash_tree(args.upstream, published_only=args.published_only)
        if up_entries != actual:
            print("FAIL: vendored copy differs from upstream directory", file=sys.stderr)
            for k in sorted(set(actual) ^ set(up_entries)):
                print(f"  only-one: {k}", file=sys.stderr)
            for k in sorted(set(actual) & set(up_entries)):
                if actual[k] != up_entries[k]:
                    print(f"  diff: {k} vendor={actual[k]} upstream={up_entries[k]}", file=sys.stderr)
            return 1
        print(f"OK (upstream): byte-identical ({len(up_entries)} files, tree SHA-256 {up_sha})")

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
