#!/usr/bin/env python3
"""Overlay for a scratch Client R14 tree: switch relayer_v2 to Registry V1 / Entry V1 for upgradeable devnet pools."""
import hashlib
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
PINNED_SHA256 = (HERE / "pin22-client-r14.sha256").read_text().split()[0]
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
    assert got == PINNED_SHA256, f"relayer_v2.rs is not the pinned Client R14 source: {got}"
    text = raw.decode()
    assert text.count(OLD) == 1
    path.write_text(text.replace(OLD, NEW))
    print("relayer_v2.rs (R14): Registry V1 / Entry V1 address derivation applied")


if __name__ == "__main__":
    main()
