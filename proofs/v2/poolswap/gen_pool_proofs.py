#!/usr/bin/env python3
"""Mechanically re-target the crate's Poseidon2 proof and the step-2 equality to the Pool translation.

In the full-swap Pool translation (namespace AspisV2Pool) the crate's items are emitted under
`AspisV2Pool.solmath_fields.*` with the same bodies as in the crate's own translation
(namespace SolmathFields).  This script rewrites only namespace, import and qualified-name
prefixes; every proof line is otherwise unchanged.

  gen_pool_proofs.py CRATE_POSEIDON_LEAN POSEIDON_EQUIV_LEAN OUT_DIR
writes OUT_DIR/CratePool.lean and OUT_DIR/PoseidonEquivPool.lean and prints their SHA-256.
"""
from hashlib import sha256
from pathlib import Path
import sys


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        raise SystemExit(f"expected exactly one {old!r}")
    return text.replace(old, new)


def crate_pool(src: str) -> str:
    s = once(src, "import SolmathFields.Funs\n", "import AspisV2Pool.Funs\n")
    s = once(s, "namespace SolmathFields.Correct\n", "namespace AspisV2Pool.solmath_fields.Correct\n")
    s = once(s, "end SolmathFields.Correct\n", "end AspisV2Pool.solmath_fields.Correct\n")
    if "SolmathFields" in s:
        raise SystemExit("unexpected SolmathFields reference left in CratePool")
    return s


def equiv_pool(src: str) -> str:
    s = once(src, "import Poseidon\n", "import poolswap.CratePool\n")
    s = once(s, "namespace V2.PoolSwap.PoseidonEquiv\n", "namespace V2.PoolSwap.PoseidonEquivPool\n")
    s = once(s, "end V2.PoolSwap.PoseidonEquiv\n", "end V2.PoolSwap.PoseidonEquivPool\n")
    s = s.replace("SolmathFields.Correct", "AspisV2Pool.solmath_fields.Correct")
    s = s.replace("SolmathFields.poseidon2", "AspisV2Pool.solmath_fields.poseidon2")
    if "SolmathFields" in s:
        raise SystemExit("unexpected SolmathFields reference left in PoseidonEquivPool")
    return s


def main() -> None:
    crate, equiv, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
    out.mkdir(parents=True, exist_ok=True)
    for name, text in (("CratePool.lean", crate_pool(crate.read_text())),
                       ("PoseidonEquivPool.lean", equiv_pool(equiv.read_text()))):
        (out / name).write_text(text)
        print(sha256(text.encode()).hexdigest(), name)


if __name__ == "__main__":
    main()
