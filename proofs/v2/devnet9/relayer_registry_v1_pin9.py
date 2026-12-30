#!/usr/bin/env python3
"""Overlay for a scratch copy of the pinned Client R16 tree: relayer_v2 settles
against a devnet pool whose verifier policy uses the Registry V1 branch.

The V2-PIN-9 devnet pools set only POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY
(so programs stay upgradeable for devnet SOL recovery), so the terminal instruction
names the Registry V1 and Entry V1 PDAs. The pinned R16 relayer_v2 derives the
Registry V2 and Entry V2 addresses (used by immutable-deployment LiteSVM suites).
This script verifies the exact R16 relayer_v2.rs SHA-256 and replaces those two
address derivations, and nothing else.

Usage: relayer_registry_v1.py <tree>
"""
import hashlib
import pathlib
import sys

PINNED_SHA256 = "517bb5dbe12054b5e99b4ae0bcf38e3cf23c4dc3d7eaef2de403072b0fe4ac7b"  # V2-PIN-9 relayer_v2.rs
OLD = """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address("""
NEW = """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_address("""


def main() -> None:
    path = pathlib.Path(sys.argv[1]) / "v2-wallet-service/src/bin/relayer_v2.rs"
    raw = path.read_bytes()
    got = hashlib.sha256(raw).hexdigest()
    assert got == PINNED_SHA256, f"relayer_v2.rs is not the pinned R16 source: {got}"
    text = raw.decode()
    assert text.count(OLD) == 1
    path.write_text(text.replace(OLD, NEW))
    print("relayer_v2.rs: Registry V1 / Entry V1 address derivation applied")


if __name__ == "__main__":
    main()
