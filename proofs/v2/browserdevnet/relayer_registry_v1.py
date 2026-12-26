#!/usr/bin/env python3
"""Overlay for a scratch copy of the pinned tree: relayer_v2 settles against a pool
whose verifier policy uses the Registry V1 branch.

The V2-PIN-5 devnet pools (DEVNET5.md) set only POOL_V1_VERIFIER_POLICY_FLAG_IMMUTABLE_REGISTRY, so the
terminal instruction must name the Registry V1 and Entry V1 accounts. The pinned relayer_v2
derives the Registry V2 and Entry V2 addresses (the immutable-deployment branch used by the
LiteSVM suites). This script replaces exactly those two address derivations, as
v2_devnet5_helper.rs does for immutable_deployment = false, and nothing else.

Usage: relayer_registry_v1.py <tree>
"""
import hashlib, pathlib, sys

PINNED_SHA256 = "ef7ce462b694a27b36488a2b498b6f5875480aed736eb5edfa4bf4aeeee641fe"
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
