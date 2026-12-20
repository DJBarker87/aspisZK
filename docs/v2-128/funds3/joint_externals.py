#!/usr/bin/env python3
"""Generate joint-compatible AspisV2Pool/{TypesExternal,FunsExternal}.lean from the
pinned V2-PIN-2 templates so AspisV2Pool.Funs (19acebaa...), AspisV2.Funs
(d43f8547...), iff.TopIff, BCHLink.Cost, BCHLink.Refinement, and all untouched
docs/v2-128/funds2/*.lean modules can be imported together in one Lean 4.36.0-rc2
module without modifying any pinned generated Types.lean or Funs.lean file.

Design:
- AspisV2Pool/TypesExternal.lean publicly imports AspisV2.TypesExternal so the six
  shared external types (core.cell.RefCell, core.cell.Ref, core.str.error.Utf8Error,
  alloc.rc.Rc, solana_pubkey.Pubkey, solana_hash.Hash) are definitionally identical
  across both crates, declaring only the three Pool-specific external types
  (MaybeUninit, Chunks, Rent).
- AspisV2Pool/FunsExternal.lean scopes the 17 colliding FunsExternal declarations
  inside `namespace AspisV2Pool ... end AspisV2Pool` so:
  (a) zero constant-name collisions occur when AspisV2.Funs and AspisV2Pool.Funs
      are imported together;
  (b) AspisV2Pool/Funs.lean (19acebaa...) compiles byte-for-byte unchanged;
  (c) all seven untouched docs/v2-128/funds2/*.lean modules compile unchanged; and
  (d) all precompiled AspisV2 / fwd8 / rev / iff / BCHLink oleans are reused verbatim.

Pinned input SHA-256 verification:
- AspisV2Pool/TypesExternal_Template.lean : 35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4
- AspisV2Pool/FunsExternal_Template.lean  : ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717
- AspisV2Pool/Types.lean                  : 03cdf99dedf165ea67cdea6ab2f5c04bbad203b41bd0331f2f019c74005d2e78
- AspisV2Pool/Funs.lean                   : 19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b
"""

import hashlib
import re
import sys
from pathlib import Path

EXPECTED_SHAS = {
    "TypesExternal": "35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4",
    "FunsExternal": "ec2903ec8c2f5a234c9293dd86a10b345f49b9b4c280b5f6e19b15d146305717",
    "Types": "03cdf99dedf165ea67cdea6ab2f5c04bbad203b41bd0331f2f019c74005d2e78",
    "Funs": "19acebaa3332f0b5222d71c257a352b610c570575e0aec3c9068f543caf50d9b",
}

SHARED_TYPES = {
    "core.cell.RefCell",
    "core.cell.Ref",
    "core.str.error.Utf8Error",
    "alloc.rc.Rc",
    "solana_pubkey.Pubkey",
    "solana_hash.Hash",
}

COLLIDING_FUNS = {
    "Slice.Insts.CoreCmpPartialEqArray.eq",
    "Slice.Insts.CoreCmpPartialEqArray.ne",
    "core.cell.Ref.Insts.CoreOpsDerefDeref.deref",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
    "core.str.converts.from_utf8",
    "solana_account_info.AccountInfo.try_borrow_data",
    "solana_clock.Clock.Insts.Solana_sysvarSysvar.get",
    "solana_hash.Hash.to_bytes",
    "solana_program.program.set_return_data",
    "solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq",
    "solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref",
    "solana_pubkey.Pubkey.create_program_address",
    "solana_pubkey.Pubkey.create_with_seed",
    "solana_pubkey.Pubkey.new_from_array",
    "solana_pubkey.Pubkey.to_bytes",
    "solana_sdk_ids.bpf_loader_upgradeable.id",
    "solana_sha256_hasher.hashv",
}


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
        print(f"Usage: {sys.argv[0]} PIN2_POOL_SRC_DIR OUT_POOL_SRC_DIR", file=sys.stderr)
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

    # 1. Generate joint AspisV2Pool/TypesExternal.lean
    te_header, te_decls = split_decls(te_path.read_text())
    te_header = te_header.replace(
        "public import Aeneas\n",
        "public import Aeneas\npublic import AspisV2.TypesExternal\n",
        1,
    )
    kept_types = [blk for name, blk in te_decls if name not in SHARED_TYPES]
    if len(te_decls) - len(kept_types) != len(SHARED_TYPES):
        raise RuntimeError("Unexpected SHARED_TYPES match count")
    (out_dir / "TypesExternal.lean").write_text(te_header + "".join(kept_types))

    # 2. Generate joint AspisV2Pool/FunsExternal.lean (scope the 17 colliding funs inside namespace AspisV2Pool)
    fe_header, fe_decls = split_decls(fe_path.read_text())
    kept_global = []
    scoped_blocks = []
    for name, blk in fe_decls:
        if name in COLLIDING_FUNS:
            scoped_blocks.append(blk)
        else:
            kept_global.append(blk)
    if len(scoped_blocks) != len(COLLIDING_FUNS):
        raise RuntimeError(f"Expected {len(COLLIDING_FUNS)} colliding funs, got {len(scoped_blocks)}")

    scoped_section = (
        "\nnamespace AspisV2Pool\n\n"
        + "".join(scoped_blocks)
        + "\nend AspisV2Pool\n"
    )
    (out_dir / "FunsExternal.lean").write_text(fe_header + "".join(kept_global) + scoped_section)

    # 3. Copy Types.lean and Funs.lean byte-for-byte unchanged
    (out_dir / "Types.lean").write_bytes(t_path.read_bytes())
    (out_dir / "Funs.lean").write_bytes(f_path.read_bytes())

    assert sha256(out_dir / "Types.lean") == EXPECTED_SHAS["Types"]
    assert sha256(out_dir / "Funs.lean") == EXPECTED_SHAS["Funs"]
    print(
        f"OK: wrote joint AspisV2Pool externals to {out_dir} "
        f"(shared {len(SHARED_TYPES)} types via AspisV2.TypesExternal, "
        f"scoped {len(COLLIDING_FUNS)} colliding funs under namespace AspisV2Pool; "
        f"Types.lean and Funs.lean byte-identical)"
    )


if __name__ == "__main__":
    main()
