#!/usr/bin/env python3
"""Overlay for a scratch copy of the pinned tree: relayer_v2 settles against a pool
whose verifier policy uses the Registry V1 branch.

The V2-PIN-6 devnet pools (DEVNET6.md, as the V2-PIN-5 pools of DEVNET5.md) set only POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY, so the
terminal instruction must name the Registry V1 and Entry V1 accounts. The client R12 relayer_v2
derives the Registry V2 and Entry V2 addresses (the immutable-deployment branch used by the
LiteSVM suites). This script replaces exactly those two address derivations, as
v2_devnet6_helper.rs does for immutable_deployment = false, and nothing else.

Usage: relayer_registry_v1.py <tree>
"""
import hashlib, pathlib, sys

PINNED_SHA256 = "7c72070e50a505307c0823fc1c6e0e5a39742cef55db485a3b6d312808d01739"  # client R12 relayer_v2.rs
OLD = """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_v2_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_v2_address("""
NEW = """    let reg_pk =
        aspis_pool::registry::pool_v1_verifier_registry_address(&cfg.registry, &pf.master).0;
    let entry_pk = aspis_pool::registry::pool_v1_verifier_entry_address("""

def main():
    path = pathlib.Path(sys.argv[1]) / "v2-wallet-service/src/bin/relayer_v2.rs"
    raw = path.read_bytes()
    got = hashlib.sha256(raw).hexdigest()
    assert got == PINNED_SHA256, f"relayer_v2.rs is not the pinned source: {got}"
    text = raw.decode()
    assert text.count(OLD) == 1
    path.write_text(text.replace(OLD, NEW))
    print("relayer_v2.rs: Registry V1 / Entry V1 address derivation applied")

main()
