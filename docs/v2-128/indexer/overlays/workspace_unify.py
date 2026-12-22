#!/usr/bin/env python3
"""Reproducible overlay: move v2-browser-wallet and v2-wallet-service into the root Cargo workspace.

Addresses PARITY2.md item A15 without modifying the V2-PIN-5R pinned tree in place.
Apply ONLY to a fresh copy of the repository when cutting a future pin.
"""
import argparse
import re
from pathlib import Path


def strip_standalone_workspace_and_patch(toml_text: str) -> str:
    # Remove standalone `[workspace]` header line (possibly followed by blank line).
    text = re.sub(r"(?m)^\[workspace\]\s*\n+", "", toml_text)
    # Remove `[profile.release]` blocks (workspace root already owns profiles).
    text = re.sub(r"(?ms)\n*\[profile\.release(?:\.[^\]]+)?\]\n(?:[^\[]*\n?)*?(?=\n\[|\Z)", "\n", text)
    # Remove trailing `[patch.crates-io]` block (Cargo ignores it in non-root members).
    text = re.sub(
        r"(?ms)\n*\[patch\.crates-io\]\nsolana-system-interface\s*=\s*\{[^}]+\}\s*\n?",
        "\n",
        text,
    )
    return text.rstrip() + "\n"


def apply(repo: Path, check_only: bool = False) -> None:
    root_toml = repo / "Cargo.toml"
    src = root_toml.read_text()

    members_anchor = '    "crates/aspis-trace-writers/poseidon",\n]'
    if members_anchor not in src:
        raise SystemExit("root Cargo.toml members anchor not found")
    new_members = (
        '    "crates/aspis-trace-writers/poseidon",\n'
        '    "crates/aspis-pq-notes",\n'
        '    "crates/aspis-wallet",\n'
        '    "v2-browser-wallet",\n'
        '    "v2-wallet-service",\n'
        "]"
    )
    updated = src.replace(members_anchor, new_members, 1)

    old_exclude = (
        'exclude = ["docs", "archive", "crates/aspis-prover-check", '
        '"crates/aspis-prover-cert", "v2-browser-wallet", "v2-wallet-service"]'
    )
    new_exclude = (
        'exclude = ["docs", "archive", "crates/aspis-prover-check", '
        '"crates/aspis-prover-cert"]'
    )
    if old_exclude not in updated:
        raise SystemExit("root Cargo.toml exclude line not found")
    updated = updated.replace(old_exclude, new_exclude, 1)

    patch_block = (
        "\n[patch.crates-io]\n"
        'solana-system-interface = { path = "demo-solflare-browser/vendor/solana-system-interface-1.0.0" }\n'
    )
    if "[patch.crates-io]" not in updated:
        updated = updated.rstrip() + "\n" + patch_block

    child_paths = [
        repo / "crates/aspis-pq-notes/Cargo.toml",
        repo / "crates/aspis-wallet/Cargo.toml",
        repo / "v2-browser-wallet/Cargo.toml",
        repo / "v2-wallet-service/Cargo.toml",
    ]
    child_updates = []
    for p in child_paths:
        csrc = p.read_text()
        cupd = strip_standalone_workspace_and_patch(csrc)
        child_updates.append((p, cupd))

    if check_only:
        print("check ok: all anchors matched for workspace unification overlay")
        return

    root_toml.write_text(updated)
    for p, cupd in child_updates:
        p.write_text(cupd)
    print("applied workspace unification overlay (root Cargo.toml + 4 child Cargo.toml files)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("repo", type=Path)
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args()
    apply(args.repo, check_only=args.check)


if __name__ == "__main__":
    main()
