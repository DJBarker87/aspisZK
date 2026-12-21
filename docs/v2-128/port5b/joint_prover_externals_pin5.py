#!/usr/bin/env python3
"""Generate coexisting V2-PIN-5 AspisV2Prover/{TypesExternal,FunsExternal}.lean.

Verifies the pinned V2-PIN-5 verifier and prover translation hashes from
docs/v2-128/pin5/pin5-lean.sha256 without modifying any Funs.lean or Types.lean:
  - AspisV2/Funs.lean                       : 323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d
  - AspisV2/Types.lean                      : 7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61
  - AspisV2/TypesExternal_Template.lean     : 0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910
  - AspisV2/FunsExternal_Template.lean      : 55183fd49641edf1f4a36ee6ec2d7c0548d9fb0b4ceffaf8b793ae3399c96181
  - AspisV2Prover/Funs.lean                 : 6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8
  - AspisV2Prover/Types.lean                : 00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38
  - AspisV2Prover/TypesExternal_Template.lean : 42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c
  - AspisV2Prover/FunsExternal_Template.lean  : 1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849

Changes made ONLY to the generated AspisV2Prover/{TypesExternal,FunsExternal}.lean:
  1. TypesExternal.lean adds `public import AspisV2.TypesExternal` and removes the
     1 duplicate declaration `alloc.collections.TryReserveError`.
  2. FunsExternal.lean adds `public import AspisV2.FunsExternal` and removes the
     9 duplicate declarations:
       - Slice.Insts.CoreCmpPartialEqArray.ne
       - alloc.vec.Vec.try_reserve_exact
       - core.iter.traits.iterator.Iterator.any.default
       - core.mem.drop
       - core.option.Option.Insts.CoreCmpPartialEqOption.eq
       - core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
       - core.option.Option.Insts.CoreOpsTry_traitTry.branch
       - core.result.Result.is_err
       - core.slice.Slice.as_chunks

Both AspisV2/Funs.lean and AspisV2Prover/Funs.lean (and their Types.lean files)
are copied verbatim and verified untouched.
"""

from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

EXPECTED_PROVER = {
    "TypesExternal_Template.lean": "42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c",
    "FunsExternal_Template.lean": "1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849",
    "Types.lean": "00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38",
    "Funs.lean": "6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8",
}

EXPECTED_OUT = {
    "TypesExternal.lean": "be54bc8eba92930072de6c0902c89ea5d76412ff2d6e21973015b0291c8fefbb",
    "FunsExternal.lean": "4c6946127afad0d86990607cc45bed8a944e022df91fe159a5979da12cb69327",
}

SHARED_TYPES = {
    "alloc.collections.TryReserveError",
}

SHARED_FUNS = {
    "Slice.Insts.CoreCmpPartialEqArray.ne",
    "alloc.vec.Vec.try_reserve_exact",
    "core.iter.traits.iterator.Iterator.any.default",
    "core.mem.drop",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
    "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
    "core.result.Result.is_err",
    "core.slice.Slice.as_chunks",
}


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def split_decls(text: str):
    parts = re.split(r"(?=/-- \[)", text)
    header = parts[0]
    decls = []
    for block in parts[1:]:
        m = re.search(r"^axiom\s+(\S+)", block, re.M)
        if not m:
            raise ValueError(f"Could not find axiom name in block:\n{block[:200]}")
        decls.append((m.group(1), block))
    return header, decls


def generate(prover_raw_dir: Path, out_dir: Path) -> None:
    out_dir.mkdir(parents=True, exist_ok=True)
    for name, expected in EXPECTED_PROVER.items():
        p = prover_raw_dir / name
        got = sha256(p)
        if got != expected:
            raise ValueError(f"V2-PIN-5 hash mismatch for {p}: got {got}, expected {expected}")

    # TypesExternal.lean
    te_header, te_decls = split_decls((prover_raw_dir / "TypesExternal_Template.lean").read_text())
    marker = "public import Aeneas\n"
    if marker not in te_header:
        raise ValueError("Missing `public import Aeneas` in TypesExternal_Template.lean")
    te_header = te_header.replace(marker, marker + "public import AspisV2.TypesExternal\n", 1)
    dropped_types = set()
    kept_types = []
    for name, block in te_decls:
        if name in SHARED_TYPES:
            dropped_types.add(name)
        else:
            kept_types.append(block)
    if dropped_types != SHARED_TYPES:
        raise ValueError(f"Expected to drop {SHARED_TYPES}, actually dropped {dropped_types}")
    te_out = out_dir / "TypesExternal.lean"
    te_out.write_text(te_header + "".join(kept_types))

    # FunsExternal.lean
    fe_header, fe_decls = split_decls((prover_raw_dir / "FunsExternal_Template.lean").read_text())
    marker = "public import AspisV2Prover.Types\n"
    if marker not in fe_header:
        raise ValueError("Missing `public import AspisV2Prover.Types` in FunsExternal_Template.lean")
    fe_header = fe_header.replace(marker, marker + "public import AspisV2.FunsExternal\n", 1)
    dropped_funs = set()
    kept_funs = []
    for name, block in fe_decls:
        if name in SHARED_FUNS:
            dropped_funs.add(name)
        else:
            kept_funs.append(block)
    if dropped_funs != SHARED_FUNS:
        raise ValueError(f"Expected to drop {SHARED_FUNS}, actually dropped {dropped_funs}")
    fe_out = out_dir / "FunsExternal.lean"
    fe_out.write_text(fe_header + "".join(kept_funs))

    for name, expected in EXPECTED_OUT.items():
        got = sha256(out_dir / name)
        if got != expected:
            raise ValueError(f"Output hash mismatch for {name}: got {got}, expected {expected}")


def main() -> None:
    if len(sys.argv) != 3:
        print(f"Usage: {sys.argv[0]} PIN5_PROVER_RAW_DIR OUT_PROVER_SRC_DIR", file=sys.stderr)
        sys.exit(2)
    generate(Path(sys.argv[1]), Path(sys.argv[2]))
    print("Generated coexisting V2-PIN-5 AspisV2Prover/{TypesExternal,FunsExternal}.lean (hashes verified).")


if __name__ == "__main__":
    main()
