#!/usr/bin/env python3
"""Generate joint-compatible AspisV2Pool/{TypesExternal,FunsExternal}.lean from the
pinned V2-PIN-2 templates so AspisV2Pool.Funs (19acebaa...), AspisV2.Funs (d43f8547...),
iff.TopIff, Cost3.Proved, BCHLink.*, all untouched docs/v2-128/funds2/*.lean modules,
docs/v2-128/funds3/*.lean, and docs/v2-128/funds4/*.lean compile together in one Lean
4.36.0-rc2 environment without modifying any pinned generated Types.lean or Funs.lean file
or breaking AspisV2/FunsExternal.lean (85c5228c...).

Exact classification of the 17 colliding FunsExternal declarations (REFEREE-FUNDS3 Finding 5):
1. 3 stdlib functions defined concretely in BOTH crates (ZERO axiom duplication, provably
   definitionally equal `rfl` to AspisV2/FunsExternal.lean's library.py/library4.py defs):
   - Slice.Insts.CoreCmpPartialEqArray.eq
   - Slice.Insts.CoreCmpPartialEqArray.ne
   - core.option.Option.Insts.CoreCmpPartialEqOption.eq
   Replacing these 3 Pool axioms with the exact concrete stdlib `def`s from
   refine/library.py + refine/library4.py eliminates all 3 def-vs-axiom discrepancies,
   removes 3 axioms from `pool_host`, and lets `verify_return_data_w24` discharge
   `lane.tree.next_leaf_index + 1 = nextIdx` with zero proposed rows.
2. 4 crate-local-type SDK axioms that CANNOT share one Lean declaration with AspisV2
   without re-extracting pinned Types.lean under a new pin, because their signatures
   reference crate-local Types.lean inductives (`AspisV2.*` vs `AspisV2Pool.*`):
   - solana_account_info.AccountInfo.try_borrow_data (crate-local AccountInfo, ProgramError)
   - solana_clock.Clock.Insts.Solana_sysvarSysvar.get (crate-local Clock, ProgramError)
   - solana_pubkey.Pubkey.create_program_address (crate-local PubkeyError)
   - solana_pubkey.Pubkey.create_with_seed (crate-local PubkeyError)
3. 10 identical-signature SDK/stdlib axioms whose meanings agree across both crates, kept
   scoped under `namespace AspisV2Pool` strictly because pinned `AspisV2/FunsExternal.lean`
   (85c5228c..., depended on by all 409 precompiled refine modules) declares all 43 verifier
   externals in one monolithic root-namespace module: importing `AspisV2.FunsExternal` from
   `AspisV2Pool/FunsExternal.lean` pulls root-level `try_borrow_data` and `Clock.get` into
   every non-module importer of `AspisV2Pool.Funs`, shadowing `open AspisV2Pool` in untouched
   `funds2/RuntimeRows24.lean:113` and `funds3/WholeDispatch24.lean:228`. Cross-crate proofs
   equating any of these 10 carry an explicit bridge predicate (`JointExternalAgreement24`).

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

# 3 pure Rust stdlib functions given identical concrete Lean definitions matching
# AspisV2/FunsExternal.lean (refine/library.py + refine/library4.py) — zero axioms.
CONCRETE_STDLIB_DEFS = {
    "Slice.Insts.CoreCmpPartialEqArray.eq": """/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::eq]:
    Concrete stdlib definition matching AspisV2/FunsExternal.lean (refine/library.py). -/
def Slice.Insts.CoreCmpPartialEqArray.eq
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => core.slice.cmp.PartialEqSlice.eq cmpPartialEqInst s a.to_slice
""",
    "Slice.Insts.CoreCmpPartialEqArray.ne": """/-- [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T]}::ne]:
    Concrete stdlib definition matching AspisV2/FunsExternal.lean (refine/library.py). -/
def Slice.Insts.CoreCmpPartialEqArray.ne
  {T : Type _} {U : Type _} {N : Std.Usize} (cmpPartialEqInst :
  core.cmp.PartialEq T U) :
  Slice T → Array U N → Result Bool :=
  fun s a => core.slice.cmp.PartialEqSlice.ne cmpPartialEqInst s a.to_slice
""",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq": """/-- [core::option::{impl core::cmp::PartialEq<core::option::Option<T>> for core::option::Option<T>}::eq]:
    Concrete stdlib definition matching AspisV2/FunsExternal.lean (refine/library4.py). -/
def core.option.Option.Insts.CoreCmpPartialEqOption.eq
  {T : Type _} (cmpPartialEqInst : core.cmp.PartialEq T T) :
  Option T → Option T → Result Bool :=
  fun a b => match a, b with
    | some x, some y => cmpPartialEqInst.eq x y
    | none, none => ok true
    | _, _ => ok false
""",
}

# 4 crate-local-type SDK axioms (necessarily separate due to crate-local Types.lean types).
SEPARATE_CRATE_TYPE_FUNS = {
    "solana_account_info.AccountInfo.try_borrow_data",
    "solana_clock.Clock.Insts.Solana_sysvarSysvar.get",
    "solana_pubkey.Pubkey.create_program_address",
    "solana_pubkey.Pubkey.create_with_seed",
}

# 10 identical-signature SDK/stdlib axioms (kept scoped to preserve pinned monolithic
# AspisV2/FunsExternal.lean 85c5228c and untouched funds2/RuntimeRows24.lean).
SCOPED_SAME_SIG_FUNS = {
    "core.cell.Ref.Insts.CoreOpsDerefDeref.deref",
    "core.str.converts.from_utf8",
    "solana_hash.Hash.to_bytes",
    "solana_program.program.set_return_data",
    "solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq",
    "solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref",
    "solana_pubkey.Pubkey.new_from_array",
    "solana_pubkey.Pubkey.to_bytes",
    "solana_sdk_ids.bpf_loader_upgradeable.id",
    "solana_sha256_hasher.hashv",
}

ALL_COLLIDING = set(CONCRETE_STDLIB_DEFS) | SEPARATE_CRATE_TYPE_FUNS | SCOPED_SAME_SIG_FUNS
assert len(CONCRETE_STDLIB_DEFS) == 3
assert len(SEPARATE_CRATE_TYPE_FUNS) == 4
assert len(SCOPED_SAME_SIG_FUNS) == 10
assert len(ALL_COLLIDING) == 17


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

    # 2. Generate joint AspisV2Pool/FunsExternal.lean:
    #    - 3 colliding stdlib functions -> concrete `def`s matching AspisV2/FunsExternal.lean (0 axioms)
    #    - 4 crate-local-type SDK axioms -> scoped in `namespace AspisV2Pool`
    #    - 10 identical-signature SDK/stdlib axioms -> scoped in `namespace AspisV2Pool`
    #      (cannot import monolithic AspisV2.FunsExternal without root-shadowing try_borrow_data
    #      and Clock.get in untouched funds2/RuntimeRows24.lean and funds3/WholeDispatch24.lean)
    fe_header, fe_decls = split_decls(fe_path.read_text())
    kept_global = []
    concrete_blocks = []
    crate_type_blocks = []
    same_sig_blocks = []
    for name, blk in fe_decls:
        if name in CONCRETE_STDLIB_DEFS:
            concrete_blocks.append(CONCRETE_STDLIB_DEFS[name] + "\n")
        elif name in SEPARATE_CRATE_TYPE_FUNS:
            crate_type_blocks.append(blk)
        elif name in SCOPED_SAME_SIG_FUNS:
            same_sig_blocks.append(blk)
        else:
            kept_global.append(blk)
    if len(concrete_blocks) != 3 or len(crate_type_blocks) != 4 or len(same_sig_blocks) != 10:
        raise RuntimeError(
            f"Unexpected partition counts: concrete={len(concrete_blocks)}, "
            f"crate_type={len(crate_type_blocks)}, same_sig={len(same_sig_blocks)}"
        )

    scoped_section = (
        "\nnamespace AspisV2Pool\n\n"
        "/- Group 1 (3 of 17): Concrete stdlib definitions identical to AspisV2/FunsExternal.lean\n"
        "   (refine/library.py + refine/library4.py). Zero axioms; provably rfl-equal to AspisV2. -/\n"
        + "".join(concrete_blocks)
        + "\n/- Group 2 (4 of 17): Crate-local-type SDK axioms referencing Types.lean inductives\n"
        "   (AccountInfo, Clock, ProgramError, PubkeyError) defined separately in AspisV2 vs AspisV2Pool. -/\n"
        + "".join(crate_type_blocks)
        + "\n/- Group 3 (10 of 17): Identical-signature SDK/stdlib axioms scoped here because\n"
        "   pinned AspisV2/FunsExternal.lean (85c5228c) is a single root-namespace module\n"
        "   whose import would root-shadow try_borrow_data/Clock.get in untouched funds2/funds3. -/\n"
        + "".join(same_sig_blocks)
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
        f"(shared {len(SHARED_TYPES)} types via AspisV2.TypesExternal; "
        f"17 colliding funs: 3 concrete stdlib defs [0 axioms], "
        f"4 crate-local-type scoped axioms, 10 monolithic-import-blocked scoped axioms; "
        f"Types.lean and Funs.lean byte-identical)"
    )


if __name__ == "__main__":
    main()
