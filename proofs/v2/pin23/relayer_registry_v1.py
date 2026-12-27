#!/usr/bin/env python3
"""Overlay for a scratch Client R15 tree: switch relayer_v2 to Registry V1 / Entry V1 for upgradeable devnet pools."""
import hashlib
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
MANIFEST = {
    line.split(maxsplit=1)[1].strip(): line.split(maxsplit=1)[0]
    for line in (HERE / "pin23-client-r15.sha256").read_text().splitlines()
    if line.strip()
}
PINNED_SHA256 = MANIFEST["v2-wallet-service/src/bin/relayer_v2.rs"]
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
    assert got == PINNED_SHA256, f"relayer_v2.rs is not the pinned Client R15 source: {got}"
    text = raw.decode()
    assert text.count(OLD) == 1
    path.write_text(text.replace(OLD, NEW))
    print("relayer_v2.rs (R15): Registry V1 / Entry V1 address derivation applied")


if __name__ == "__main__":
    main()
