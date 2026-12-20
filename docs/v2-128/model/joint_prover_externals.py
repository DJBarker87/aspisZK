#!/usr/bin/env python3
"""Generate joint-compatible AspisV2Prover/{TypesExternal,FunsExternal}.lean from the
pinned V2-PIN-2 templates so AspisV2Prover.Funs (4dced9af...) and AspisV2.Funs (d43f8547...)
coexist in one Lean 4.36.0-rc2 environment without modifying any pinned generated Types.lean
or Funs.lean file or breaking AspisV2/FunsExternal.lean (85c5228c...).

Exact classification of the colliding declarations between AspisV2 and AspisV2Prover:
1. 2 colliding external types (100% identical signatures, ZERO crate-local types):
   - core.array.iter.IntoIter
   - alloc.collections.TryReserveError
   Shared directly via `public import AspisV2.TypesExternal` (ZERO axiom duplication).
2. 11 colliding external functions (100% identical signatures, ZERO crate-local types):
   - 6 pure Rust stdlib functions already defined concretely in AspisV2/FunsExternal.lean
     (refine/library.py + refine/library4.py; ZERO axioms):
     * Slice.Insts.CoreCmpPartialEqArray.ne
     * core.mem.drop
     * core.option.Option.Insts.CoreCmpPartialEqOption.eq
     * core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
     * core.option.Option.Insts.CoreOpsTry_traitTry.branch
     * core.slice.Slice.as_chunks
   - 5 identical-signature Rust stdlib axioms shared directly via `public import AspisV2.FunsExternal`
     (ZERO axiom duplication):
     * Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
     * alloc.vec.Vec.try_reserve_exact
     * core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
     * core.iter.traits.iterator.Iterator.any.default
     * core.result.Result.is_err

Pinned input SHA-256 verification (V2-PIN-1 / V2-PIN-2 extract/lean.sha256):
- AspisV2Prover/TypesExternal_Template.lean : 21a65c6e70be49f22aeaa32675f8c76497a481c88787f6f7be7b999ff8626f3d
- AspisV2Prover/FunsExternal_Template.lean  : dd9cba183d7f9a0c2923aa3c74112c3815f528f81f697080d7f0effd02748dfb
- AspisV2Prover/Types.lean                  : 5d4485fb0be7cf79fa03c22f2086780a725d177e40c75d181b06987638f49ff9
- AspisV2Prover/Funs.lean                   : 4dced9af8d93dbef2d319e63aecf00a6b27412d048457dbc45b81e44cb43ff9d
"""

import hashlib
import re
import sys
from pathlib import Path

EXPECTED_SHAS = {
    "TypesExternal": "21a65c6e70be49f22aeaa32675f8c76497a481c88787f6f7be7b999ff8626f3d",
    "FunsExternal": "dd9cba183d7f9a0c2923aa3c74112c3815f528f81f697080d7f0effd02748dfb",
    "Types": "5d4485fb0be7cf79fa03c22f2086780a725d177e40c75d181b06987638f49ff9",
    "Funs": "4dced9af8d93dbef2d319e63aecf00a6b27412d048457dbc45b81e44cb43ff9d",
}

SHARED_TYPES = {
    "core.array.iter.IntoIter",
    "alloc.collections.TryReserveError",
}

SHARED_FUNS = {
    # 6 concrete stdlib definitions in AspisV2/FunsExternal.lean (refine/library.py + library4.py)
    "Slice.Insts.CoreCmpPartialEqArray.ne",
    "core.mem.drop",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
    "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
    "core.slice.Slice.as_chunks",
    # 5 identical-signature Rust stdlib axioms in AspisV2/FunsExternal.lean
    "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter",
    "alloc.vec.Vec.try_reserve_exact",
    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next",
    "core.iter.traits.iterator.Iterator.any.default",
    "core.result.Result.is_err",
}

assert len(SHARED_TYPES) == 2
assert len(SHARED_FUNS) == 11


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def split_decls(text: str):
    """Split a generated Aeneas *External.lean file into (header, [(name, block), ...])."""
    parts = re.split(r"(?=/-- \[)", text)
    header = parts[0]
    decls = []
    for block in parts[1:]:
        m = re.search(r"^axiom\s+(\S+)", block, re.M)
        if not m:
            raise ValueError(f"Could not find axiom name in block:\n{block[:200]}")
        decls.append((m.group(1), block))
    return header, decls


def main():
    if len(sys.argv) != 3:
        print(f"Usage: {sys.argv[0]} PIN_PROVER_SRC_DIR OUT_PROVER_SRC_DIR", file=sys.stderr)
        sys.exit(2)

    src_dir = Path(sys.argv[1])
    out_dir = Path(sys.argv[2])
    out_dir.mkdir(parents=True, exist_ok=True)

    def find_pinned(stem: str) -> Path:
        for cand in (f"{stem}_Template.lean", f"{stem}.lean"):
            p = src_dir / cand
            if p.exists():
                return p
        raise FileNotFoundError(f"Missing {stem} in {src_dir}")

    te_path = find_pinned("TypesExternal")
    fe_path = find_pinned("FunsExternal")
    t_path = src_dir / "Types.lean"
    f_path = src_dir / "Funs.lean"

    for key, p in [("TypesExternal", te_path), ("FunsExternal", fe_path), ("Types", t_path), ("Funs", f_path)]:
        got = sha256(p)
        if got != EXPECTED_SHAS[key]:
            raise RuntimeError(f"SHA-256 mismatch for {p}: got {got}, expected {EXPECTED_SHAS[key]}")

    # 1. Generate joint AspisV2Prover/TypesExternal.lean sharing 2 types from AspisV2.TypesExternal.
    te_header, te_decls = split_decls(te_path.read_text())
    if "public import Aeneas\n" not in te_header:
        raise RuntimeError("Unexpected TypesExternal header format")
    te_header = te_header.replace(
        "public import Aeneas\n",
        "public import Aeneas\npublic import AspisV2.TypesExternal\n",
        1,
    )
    kept_types = [blk for name, blk in te_decls if name not in SHARED_TYPES]
    if len(te_decls) - len(kept_types) != len(SHARED_TYPES):
        raise RuntimeError(
            f"Unexpected SHARED_TYPES match count: removed {len(te_decls) - len(kept_types)}, expected {len(SHARED_TYPES)}"
        )
    (out_dir / "TypesExternal.lean").write_text(te_header + "".join(kept_types))

    # 2. Generate joint AspisV2Prover/FunsExternal.lean sharing 11 functions from AspisV2.FunsExternal.
    fe_header, fe_decls = split_decls(fe_path.read_text())
    if "public import AspisV2Prover.Types\n" not in fe_header:
        raise RuntimeError("Unexpected FunsExternal header format")
    fe_header = fe_header.replace(
        "public import AspisV2Prover.Types\n",
        "public import AspisV2Prover.Types\npublic import AspisV2.FunsExternal\n",
        1,
    )
    kept_funs = [blk for name, blk in fe_decls if name not in SHARED_FUNS]
    if len(fe_decls) - len(kept_funs) != len(SHARED_FUNS):
        raise RuntimeError(
            f"Unexpected SHARED_FUNS match count: removed {len(fe_decls) - len(kept_funs)}, expected {len(SHARED_FUNS)}"
        )
    (out_dir / "FunsExternal.lean").write_text(fe_header + "".join(kept_funs))

    # 3. Copy Types.lean and Funs.lean byte-for-byte unchanged.
    (out_dir / "Types.lean").write_bytes(t_path.read_bytes())
    (out_dir / "Funs.lean").write_bytes(f_path.read_bytes())

    assert sha256(out_dir / "Types.lean") == EXPECTED_SHAS["Types"]
    assert sha256(out_dir / "Funs.lean") == EXPECTED_SHAS["Funs"]
    print(
        f"OK: wrote joint AspisV2Prover externals to {out_dir} "
        f"(shared {len(SHARED_TYPES)} types via AspisV2.TypesExternal, "
        f"shared {len(SHARED_FUNS)} funs via AspisV2.FunsExternal [6 concrete stdlib defs + 5 axioms]; "
        f"Types.lean and Funs.lean byte-identical)"
    )


if __name__ == "__main__":
    main()
