#!/usr/bin/env python3
"""Byte-reproducible V2-PIN-5 shared externals generator for AspisV2Pool and AspisV2Client.

Unifies duplicated SDK/stdlib external declarations across the pinned V2-PIN-5
Aeneas translations while keeping every generated `Types.lean`, `Funs.lean`,
`AspisV2/{TypesExternal,FunsExternal}.lean`, and `AspisV2Prover/{TypesExternal,FunsExternal}.lean`
file byte-identical.

Pinned raw inputs (verified against `docs/v2-128/pin18/pin18-raw-lean.sha256` and
`docs/v2-128/xclient6/raw.sha256`):
  - AspisV2Pool/TypesExternal_Template.lean   : 9afe62cd7b5bc622ca929ca1cedf9d6a78362b57760fcf9093e51560559b015c
  - AspisV2Pool/FunsExternal_Template.lean    : 185db160fb9b39ee612219166ea024c827ac9b825107aa0aa8d3b1724de19b04
  - AspisV2Pool/Types.lean                    : fd4e5c5e2f1a636624d36cdae6c43b17d6161632c1983e096008453d9a515c27
  - AspisV2Pool/Funs.lean                     : 3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51
  - AspisV2Client/TypesExternal_Template.lean : 16cebf8ff315df175f298764992d62a6dac31f6e158abb3515777f5a77d87575
  - AspisV2Client/FunsExternal_Template.lean  : 12bc307c211a5791eec74b604f645a83c70bf9612b1b88fc63056c876ea53206
  - AspisV2Client/Types.lean                  : 785a087e8cef25673b5785172fee300e400284b4850f8a7950573ccee3f3f42d
  - AspisV2Client/Funs.lean                   : 83aeeae310a2aec93cdde282f3ee0c0e61c0165247184d70c3e15bef50600bec

Modes:
  pool-verifier         Generate AspisV2Pool/{TypesExternal,FunsExternal}.lean sharing all
                        6 overlapping types and 13 identical-signature functions (3 concrete
                        stdlib defs + all 10 JointExternalAgreement24 externals) with
                        AspisV2.{TypesExternal,FunsExternal}.
  pool-verifier-prover  Additionally share `core.mem.maybe_uninit.MaybeUninit` and the 2
                        prover-overlapping stdlib functions (`BoxArray...try_from`,
                        `alloc.vec.Vec.into_boxed_slice`) with AspisV2Prover.{TypesExternal,FunsExternal},
                        leaving only the 4 crate-local-type SDK axioms scoped in AspisV2Pool.
  client                Generate AspisV2Client/{TypesExternal,FunsExternal}.lean sharing
                        `MaybeUninit`, `BTreeSet`, `TryReserveError`, `zeroize.Zeroizing`,
                        `getrandom.error.Error`, and all 39 identical-crate functions
                        (including `zeroize.Zeroizing.{new,zeroize,as_ref,deref}`,
                        `Array.Insts.ZeroizeZeroize.zeroize`, `zeroize.Zeroize.Blanket.zeroize`)
                        with AspisV2 / AspisV2Prover, while retaining the concrete `IntoIter`
                        and `Option.and_then` interpretations from `clientproof3`.

Usage:
  joint_externals_pin5.py --mode MODE RAW_SRC_DIR OUT_DIR
  joint_externals_pin5.py --check --mode MODE RAW_SRC_DIR OUT_DIR
"""

from __future__ import annotations

import argparse
import hashlib
import re
import sys
from pathlib import Path

EXPECTED_POOL_RAW = {
    "TypesExternal_Template.lean": "9afe62cd7b5bc622ca929ca1cedf9d6a78362b57760fcf9093e51560559b015c",
    "FunsExternal_Template.lean": "185db160fb9b39ee612219166ea024c827ac9b825107aa0aa8d3b1724de19b04",
    "Types.lean": "fd4e5c5e2f1a636624d36cdae6c43b17d6161632c1983e096008453d9a515c27",
    "Funs.lean": "3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51",
}

EXPECTED_CLIENT_RAW = {
    "TypesExternal_Template.lean": "16cebf8ff315df175f298764992d62a6dac31f6e158abb3515777f5a77d87575",
    "FunsExternal_Template.lean": "12bc307c211a5791eec74b604f645a83c70bf9612b1b88fc63056c876ea53206",
    "Types.lean": "785a087e8cef25673b5785172fee300e400284b4850f8a7950573ccee3f3f42d",
    "Funs.lean": "83aeeae310a2aec93cdde282f3ee0c0e61c0165247184d70c3e15bef50600bec",
}

# 6 external types shared identically between AspisV2 and AspisV2Pool
POOL_VERIFIER_SHARED_TYPES = {
    "core.cell.RefCell",
    "core.cell.Ref",
    "core.str.error.Utf8Error",
    "alloc.rc.Rc",
    "solana_pubkey.Pubkey",
    "solana_hash.Hash",
}

# 1 additional external type shared between AspisV2Pool and AspisV2Prover
POOL_PROVER_SHARED_TYPES = {
    "core.mem.maybe_uninit.MaybeUninit",
}

# Group 1 (3): pure stdlib functions concretely defined in AspisV2.FunsExternal
# (refine/library.py + refine/library4.py) — zero axioms.
POOL_CONCRETE_STDLIB_FUNS = {
    "Slice.Insts.CoreCmpPartialEqArray.eq",
    "Slice.Insts.CoreCmpPartialEqArray.ne",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
}

# Group 2 (4): crate-local-type SDK axioms referencing Types.lean inductives
# (`AccountInfo`, `Clock`, `ProgramError`, `PubkeyError`) defined separately per crate.
POOL_SEPARATE_CRATE_TYPE_FUNS = {
    "solana_account_info.AccountInfo.try_borrow_data",
    "solana_clock.Clock.Insts.Solana_sysvarSysvar.get",
    "solana_pubkey.Pubkey.create_program_address",
    "solana_pubkey.Pubkey.create_with_seed",
}

# Group 3 (10): identical-signature, identical-crate-version SDK/stdlib externals
# previously bridged by JointExternalAgreement24 / JointSha256Agreement.
# Every source path and line number matches verbatim across AspisV2 and AspisV2Pool:
#   core::cell::Ref::deref                  (/rustc/library/core/src/cell.rs:1631)
#   core::str::converts::from_utf8          (/rustc/library/core/src/str/converts.rs:89)
#   solana_hash::Hash::to_bytes             (solana-hash-2.3.0/src/lib.rs:148)
#   solana_program::program::set_return_data(solana-program-2.3.0/src/program.rs:106)
#   solana_pubkey::Pubkey::eq               (solana-pubkey-2.4.0/src/lib.rs:164)
#   solana_pubkey::Pubkey::as_ref           (solana-pubkey-2.4.0/src/lib.rs:991)
#   solana_pubkey::Pubkey::new_from_array   (solana-pubkey-2.4.0/src/lib.rs:471)
#   solana_pubkey::Pubkey::to_bytes         (solana-pubkey-2.4.0/src/lib.rs:960)
#   solana_sdk_ids::bpf_loader_upgradeable  (solana-sdk-ids-2.2.1/src/lib.rs:16)
#   solana_sha256_hasher::hashv             (solana-sha256-hasher-2.3.0/src/lib.rs:32)
POOL_UNIFIED_VERIFIER_FUNS = {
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

# Group 4 (2): identical-signature stdlib externals overlapping between
# AspisV2Pool and AspisV2Prover.
# V2-PIN-6: the Pool translation no longer contains these two externals (their only users were
# the retired width-8 code), so there is nothing left to share with AspisV2Prover.
POOL_UNIFIED_PROVER_FUNS: set[str] = set()

assert len(POOL_CONCRETE_STDLIB_FUNS) == 3
assert len(POOL_SEPARATE_CRATE_TYPE_FUNS) == 4
assert len(POOL_UNIFIED_VERIFIER_FUNS) == 10
assert len(POOL_UNIFIED_PROVER_FUNS) == 0

# AspisV2Client shared types (5 forwarded directly to AspisV2/AspisV2Prover;
# `core.array.iter.IntoIter` interpreted concretely as `List T`; 2 wallet_driver types kept).
CLIENT_FORWARDED_TYPES = {
    "core.mem.maybe_uninit.MaybeUninit",
    "alloc.collections.btree.set.BTreeSet",
    "alloc.collections.TryReserveError",
    "zeroize.Zeroizing",
    "getrandom.error.Error",
}

# AspisV2Client functions that are concrete computable stdlib definitions in AspisV2.FunsExternal.
CLIENT_CONCRETE_ROOT_FUNS = {
    "Slice.Insts.CoreCmpPartialEqArray.ne",
    "core.mem.drop",
    "core.option.Option.Insts.CoreCmpPartialEqOption.eq",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch",
    "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual",
    "core.slice.Slice.as_chunks",
}

# AspisV2Client functions with identical Lean signatures to AspisV2 / AspisV2Prover axioms.
CLIENT_FORWARDED_ROOT_FUNS = {
    "Array.Insts.CoreCmpPartialOrdArray.lt",
    "Array.Insts.CoreCmpPartialOrdArray.partial_cmp",
    "Array.Insts.CoreCmpOrd.cmp",
    "core.iter.traits.iterator.Iterator.any.default",
    "core.num.U8.reverse_bits",
    "core.num.U32.reverse_bits",
    "core.ops.range.Range.contains",
    "core.result.Result.is_err",
    "core.slice.Slice.sort_unstable",
    "Pair.Insts.CoreCmpOrd.cmp",
    "Pair.Insts.CoreCmpPartialOrdPair.lt",
    "Pair.Insts.CoreCmpPartialOrdPair.partial_cmp",
    "Pair.Insts.CoreCmpPartialEqPair.ne",
    "Pair.Insts.CoreCmpPartialEqPair.eq",
    "BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from",
    "alloc.collections.btree.set.BTreeSetTGlobal.Insts.CoreDefaultDefault.default",
    "alloc.vec.Vec.try_reserve_exact",
    "alloc.vec.Vec.into_boxed_slice",
    "alloc.vec.Vec.truncate",
    "alloc.vec.Vec.clear",
    "alloc.vec.Vec.dedup",
    "aspis_prover.host_hashv",
    "aspis_prover.state_only_hiding.volatile_store",
    "getrandom.fill",
    "speed_kernels.sha256_fast.sha256",
}

# AspisV2Client functions referencing crate-local trait/enum wrappers that forward cleanly
# to their exact `zeroize-1.8.1` / `core::sync::atomic` / `alloc` counterparts in AspisV2Prover.
CLIENT_ZEROIZE_AND_ATOMIC_WRAPPERS = {
    "alloc.collections.btree.set.BTreeSet.insert": """protected noncomputable def alloc.collections.btree.set.BTreeSet.insert
  {T : Type _} {A : Type _} (coreallocAllocatorCloneInst : core.alloc.AllocatorClone A)
  (corecmpOrdInst : core.cmp.Ord T) (s : alloc.collections.btree.set.BTreeSet T A) (x : T) :
  Result (Bool × (alloc.collections.btree.set.BTreeSet T A)) :=
  _root_.alloc.collections.btree.set.BTreeSet.insert
    { cloneCloneInst := coreallocAllocatorCloneInst.cloneCloneInst } corecmpOrdInst s x
""",
    "Array.Insts.ZeroizeZeroize.zeroize": """protected noncomputable def Array.Insts.ZeroizeZeroize.zeroize
  {Z : Type _} {N : Std.Usize} (ZeroizeInst : zeroize.Zeroize Z) (x : Array Z N) :
  Result (Array Z N) :=
  _root_.Array.Insts.ZeroizeZeroize.zeroize { zeroize := ZeroizeInst.zeroize } x
""",
    "zeroize.Zeroize.Blanket.zeroize": """protected noncomputable def zeroize.Zeroize.Blanket.zeroize
  {Z : Type _} (DefaultIsZeroesInst : zeroize.DefaultIsZeroes Z) (x : Z) : Result Z :=
  _root_.zeroize.Zeroize.Blanket.zeroize
    { coremarkerCopyInst := DefaultIsZeroesInst.coremarkerCopyInst
      coredefaultDefaultInst := DefaultIsZeroesInst.coredefaultDefaultInst } x
""",
    "zeroize.Zeroizing.new": """protected noncomputable def zeroize.Zeroizing.new
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (x : Z) :
  Result (zeroize.Zeroizing Z) :=
  _root_.zeroize.Zeroizing.new { zeroize := ZeroizeInst.zeroize } x
""",
    "zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize": """protected noncomputable def zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
  Result (zeroize.Zeroizing Z) :=
  _root_.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize { zeroize := ZeroizeInst.zeroize } x
""",
    "zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref": """protected noncomputable def zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
  {T : Type _} {Z : Type _} (coreconvertAsRefInst : core.convert.AsRef Z T)
  (ZeroizeInst : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) : Result T :=
  _root_.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref
    coreconvertAsRefInst { zeroize := ZeroizeInst.zeroize } x
""",
    "zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref": """protected noncomputable def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
  {Z : Type _} (ZeroizeInst : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) : Result Z :=
  _root_.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref { zeroize := ZeroizeInst.zeroize } x
""",
    "core.sync.atomic.compiler_fence": """protected noncomputable def core.sync.atomic.compiler_fence
  (o : core.sync.atomic.Ordering) : Result Unit :=
  _root_.core.sync.atomic.compiler_fence (match o with
    | .Relaxed => .Relaxed
    | .Release => .Release
    | .Acquire => .Acquire
    | .AcqRel => .AcqRel
    | .SeqCst => .SeqCst)
""",
}

CLIENT_CONCRETE_LOCAL_FUNS = {
    "core.option.Option.and_then": """def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTOptionInst : core.ops.function.FnOnce F T (Option U))
  (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x
""",
    "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter": """def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} (a : Array T N) :
  Result (core.array.iter.IntoIter T N) :=
  ok a.val
""",
    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next": """def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} (it : core.array.iter.IntoIter T N) :
  Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  match (it : List T) with
  | [] => ok (none, it)
  | x :: xs => ok (some x, xs)
""",
}

# Crate-local-type Debug formatting axioms and client-only wallet_driver callbacks.
CLIENT_LOCAL_AXIOM_FUNS = {
    "Slice.Insts.CoreFmtDebug.fmt",
    "Box.Insts.CoreFmtDebug.fmt",
    "f5w24_prover.wallet_driver.clear",
    "f5w24_prover.wallet_driver.invoke",
    "f5w24_prover.wallet_driver.install",
    "f5w24_prover.wallet_driver.release",
    "f5w24_prover.wallet_driver.reserve_seed",
}

assert (
    len(CLIENT_CONCRETE_ROOT_FUNS)
    + len(CLIENT_FORWARDED_ROOT_FUNS)
    + len(CLIENT_ZEROIZE_AND_ATOMIC_WRAPPERS)
    + len(CLIENT_CONCRETE_LOCAL_FUNS)
    + len(CLIENT_LOCAL_AXIOM_FUNS)
    == 49
)


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def split_decls(text: str) -> tuple[str, list[tuple[str, str]]]:
    """Split a generated Aeneas *External_Template.lean file into (header, [(name, block), ...])."""
    parts = re.split(r"(?=/-- \[)", text)
    header = parts[0]
    decls: list[tuple[str, str]] = []
    for block in parts[1:]:
        m = re.search(r"^axiom\s+(\S+)", block, re.M)
        if not m:
            raise ValueError(f"Could not find axiom name in block:\n{block[:200]}")
        decls.append((m.group(1), block))
    return header, decls


def generate_pool(raw_dir: Path, out_dir: Path, with_prover: bool) -> dict[str, str]:
    out_dir.mkdir(parents=True, exist_ok=True)
    for fname, expected in EXPECTED_POOL_RAW.items():
        p = raw_dir / fname
        got = sha256_file(p)
        if got != expected:
            raise RuntimeError(f"V2-PIN-5 Pool raw hash mismatch for {p}: got {got}, expected {expected}")

    # 1. TypesExternal.lean
    shared_types = set(POOL_VERIFIER_SHARED_TYPES)
    te_imports = "public import Aeneas\npublic import AspisV2.TypesExternal\n"
    if with_prover:
        shared_types |= POOL_PROVER_SHARED_TYPES
        te_imports += "public import AspisV2Prover.TypesExternal\n"

    te_header, te_decls = split_decls((raw_dir / "TypesExternal_Template.lean").read_text())
    if "public import Aeneas\n" not in te_header:
        raise RuntimeError("Missing `public import Aeneas` in Pool TypesExternal_Template.lean")
    te_header = te_header.replace("public import Aeneas\n", te_imports, 1)
    kept_types = [blk for name, blk in te_decls if name not in shared_types]
    if len(te_decls) - len(kept_types) != len(shared_types):
        raise RuntimeError(
            f"Unexpected Pool shared type count: dropped {len(te_decls) - len(kept_types)}, expected {len(shared_types)}"
        )
    te_out = out_dir / "TypesExternal.lean"
    te_out.write_text(te_header + "".join(kept_types))

    # 2. FunsExternal.lean
    fe_header, fe_decls = split_decls((raw_dir / "FunsExternal_Template.lean").read_text())
    fe_imports = "public import AspisV2Pool.Types\npublic import AspisV2.FunsExternal\n"
    if with_prover:
        fe_imports += "public import AspisV2Prover.FunsExternal\n"
    if "public import AspisV2Pool.Types\n" not in fe_header:
        raise RuntimeError("Missing `public import AspisV2Pool.Types` in Pool FunsExternal_Template.lean")
    fe_header = fe_header.replace("public import AspisV2Pool.Types\n", fe_imports, 1)

    kept_global: list[str] = []
    concrete_abbrevs: list[str] = []
    crate_type_axioms: list[str] = []
    verifier_abbrevs: list[str] = []
    prover_abbrevs: list[str] = []

    for name, blk in fe_decls:
        if name in POOL_CONCRETE_STDLIB_FUNS:
            concrete_abbrevs.append(f"protected abbrev {name} := @_root_.{name}\n\n")
        elif name in POOL_SEPARATE_CRATE_TYPE_FUNS:
            crate_type_axioms.append(blk)
        elif name in POOL_UNIFIED_VERIFIER_FUNS:
            verifier_abbrevs.append(f"protected noncomputable abbrev {name} := @_root_.{name}\n\n")
        elif with_prover and name in POOL_UNIFIED_PROVER_FUNS:
            prover_abbrevs.append(f"protected noncomputable abbrev {name} := @_root_.{name}\n\n")
        else:
            kept_global.append(blk)

    assert len(concrete_abbrevs) == 3
    assert len(crate_type_axioms) == 4
    assert len(verifier_abbrevs) == 10
    assert len(prover_abbrevs) == 0

    scoped_parts = [
        "\nnamespace AspisV2Pool\n\n",
        "/- Crate-local-type SDK axioms (4) referencing Types.lean inductives\n"
        "   (AccountInfo, Clock, ProgramError, PubkeyError) generated separately per crate.\n"
        "   All 3 concrete stdlib defs, all 10 JointExternalAgreement24 externals"
        + (", and both\n   prover-overlapping stdlib externals" if with_prover else "")
        + " are inherited directly from\n"
        "   AspisV2.FunsExternal"
        + (" and AspisV2Prover.FunsExternal" if with_prover else "")
        + " with zero duplication. -/\n",
        "".join(crate_type_axioms),
        "\nend AspisV2Pool\n",
    ]

    fe_out = out_dir / "FunsExternal.lean"
    fe_out.write_text(fe_header + "".join(kept_global) + "".join(scoped_parts))

    # 2b. JointAliases.lean (imported after AspisV2Pool.Funs so AspisV2Pool/Funs.lean
    #     itself resolves all shared calls directly to `_root_.*`, while explicit
    #     `AspisV2Pool.<name>` references in downstream modules and `JointExternalAgreement24`
    #     remain definitionally equal (`rfl`) to `_root_.<name>` with zero new axioms).
    alias_imports = [
        "module",
        "public import AspisV2Pool.Funs",
        "public import AspisV2.FunsExternal",
    ]
    if with_prover:
        alias_imports.append("public import AspisV2Prover.FunsExternal")
    alias_parts = [
        "-- Auto-generated by docs/v2-128/pin5/joint_externals_pin5.py\n",
        "\n".join(alias_imports) + "\n",
        "@[expose] public section\n",
        "namespace AspisV2Pool\n\n",
        "".join(concrete_abbrevs),
        "".join(verifier_abbrevs),
    ]
    if with_prover:
        alias_parts.append("".join(prover_abbrevs))
    alias_parts.append("end AspisV2Pool\n")
    ja_out = out_dir / "JointAliases.lean"
    ja_out.write_text("".join(alias_parts))

    # 3. Copy Types.lean and Funs.lean byte-for-byte unchanged
    t_out = out_dir / "Types.lean"
    f_out = out_dir / "Funs.lean"
    t_out.write_bytes((raw_dir / "Types.lean").read_bytes())
    f_out.write_bytes((raw_dir / "Funs.lean").read_bytes())
    assert sha256_file(t_out) == EXPECTED_POOL_RAW["Types.lean"]
    assert sha256_file(f_out) == EXPECTED_POOL_RAW["Funs.lean"]

    return {
        "TypesExternal.lean": sha256_file(te_out),
        "FunsExternal.lean": sha256_file(fe_out),
        "JointAliases.lean": sha256_file(ja_out),
        "Types.lean": sha256_file(t_out),
        "Funs.lean": sha256_file(f_out),
    }


def generate_client(raw_dir: Path, out_dir: Path) -> dict[str, str]:
    out_dir.mkdir(parents=True, exist_ok=True)
    for fname, expected in EXPECTED_CLIENT_RAW.items():
        p = raw_dir / fname
        got = sha256_file(p)
        if got != expected:
            raise RuntimeError(f"V2-PIN-5R5 Client raw hash mismatch for {p}: got {got}, expected {expected}")

    # 1. TypesExternal.lean
    te_header, te_decls = split_decls((raw_dir / "TypesExternal_Template.lean").read_text())
    if "public import Aeneas\n" not in te_header:
        raise RuntimeError("Missing `public import Aeneas` in Client TypesExternal_Template.lean")
    te_header = te_header.replace(
        "public import Aeneas\n",
        "public import Aeneas\npublic import AspisV2.TypesExternal\npublic import AspisV2Prover.TypesExternal\n",
        1,
    )
    te_body = [te_header, "namespace AspisV2Client\n\n"]
    fwd_type_count = 0
    local_type_count = 0
    for name, blk in te_decls:
        if name == "core.array.iter.IntoIter":
            te_body.append(
                "/-- Concrete owning array iterator matching clientproof3/iterator.py. -/\n"
                "def core.array.iter.IntoIter (T : Type) (_N : Std.Usize) : Type := List T\n\n"
            )
        elif name in CLIENT_FORWARDED_TYPES:
            te_body.append(f"protected noncomputable abbrev {name} := @_root_.{name}\n\n")
            fwd_type_count += 1
        else:
            te_body.append(blk)
            local_type_count += 1
    assert fwd_type_count == 5 and local_type_count == 2
    te_body.append("\nend AspisV2Client\n")
    te_out = out_dir / "TypesExternal.lean"
    te_out.write_text("".join(te_body))

    # 2. FunsExternal.lean
    fe_header, fe_decls = split_decls((raw_dir / "FunsExternal_Template.lean").read_text())
    if "public import AspisV2Client.Types\n" not in fe_header:
        raise RuntimeError("Missing `public import AspisV2Client.Types` in Client FunsExternal_Template.lean")
    fe_header = fe_header.replace(
        "public import AspisV2Client.Types\n",
        "public import AspisV2Client.Types\npublic import AspisV2.FunsExternal\npublic import AspisV2Prover.FunsExternal\n",
        1,
    )
    fe_body = [fe_header, "namespace AspisV2Client\n\n"]
    counts = {"concrete_root": 0, "fwd_root": 0, "wrapper": 0, "concrete_local": 0, "local_axiom": 0}
    for name, blk in fe_decls:
        if name in CLIENT_CONCRETE_ROOT_FUNS:
            fe_body.append(f"protected abbrev {name} := @_root_.{name}\n\n")
            counts["concrete_root"] += 1
        elif name in CLIENT_FORWARDED_ROOT_FUNS:
            fe_body.append(f"protected noncomputable abbrev {name} := @_root_.{name}\n\n")
            counts["fwd_root"] += 1
        elif name in CLIENT_ZEROIZE_AND_ATOMIC_WRAPPERS:
            fe_body.append(CLIENT_ZEROIZE_AND_ATOMIC_WRAPPERS[name] + "\n")
            counts["wrapper"] += 1
        elif name in CLIENT_CONCRETE_LOCAL_FUNS:
            fe_body.append(CLIENT_CONCRETE_LOCAL_FUNS[name] + "\n")
            counts["concrete_local"] += 1
        elif name in CLIENT_LOCAL_AXIOM_FUNS:
            fe_body.append(blk)
            counts["local_axiom"] += 1
        else:
            raise RuntimeError(f"Unclassified AspisV2Client external function: {name}")
    assert counts == {
        "concrete_root": 6,
        "fwd_root": 25,
        "wrapper": 8,
        "concrete_local": 3,
        "local_axiom": 7,
    }, counts
    fe_body.append("\nend AspisV2Client\n")
    fe_out = out_dir / "FunsExternal.lean"
    fe_out.write_text("".join(fe_body))

    # 3. Copy Types.lean and Funs.lean byte-for-byte unchanged
    t_out = out_dir / "Types.lean"
    f_out = out_dir / "Funs.lean"
    t_out.write_bytes((raw_dir / "Types.lean").read_bytes())
    f_out.write_bytes((raw_dir / "Funs.lean").read_bytes())
    assert sha256_file(t_out) == EXPECTED_CLIENT_RAW["Types.lean"]
    assert sha256_file(f_out) == EXPECTED_CLIENT_RAW["Funs.lean"]

    return {
        "TypesExternal.lean": sha256_file(te_out),
        "FunsExternal.lean": sha256_file(fe_out),
        "Types.lean": sha256_file(t_out),
        "Funs.lean": sha256_file(f_out),
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--mode",
        required=True,
        choices=["pool-verifier", "pool-verifier-prover", "client"],
        help="Which cross-crate externals target to generate.",
    )
    ap.add_argument("--check", action="store_true", help="Verify generated output matches existing files in OUT_DIR.")
    ap.add_argument("raw_dir", type=Path, help="Raw pinned Aeneas emission directory.")
    ap.add_argument("out_dir", type=Path, help="Output module directory.")
    args = ap.parse_args()

    if args.check:
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            if args.mode == "pool-verifier":
                hashes = generate_pool(args.raw_dir, td_path, with_prover=False)
            elif args.mode == "pool-verifier-prover":
                hashes = generate_pool(args.raw_dir, td_path, with_prover=True)
            else:
                hashes = generate_client(args.raw_dir, td_path)
            for fname, expected in hashes.items():
                got = sha256_file(args.out_dir / fname)
                if got != expected:
                    raise SystemExit(f"MISMATCH {fname}: got {got}, expected {expected}")
            print(f"CHECK OK ({args.mode}): all {len(hashes)} files match deterministically.")
            for fname, digest in hashes.items():
                print(f"  {digest}  {fname}")
        return

    if args.mode == "pool-verifier":
        hashes = generate_pool(args.raw_dir, args.out_dir, with_prover=False)
    elif args.mode == "pool-verifier-prover":
        hashes = generate_pool(args.raw_dir, args.out_dir, with_prover=True)
    else:
        hashes = generate_client(args.raw_dir, args.out_dir)

    print(f"OK ({args.mode}): wrote unified externals to {args.out_dir}")
    for fname, digest in hashes.items():
        print(f"  {digest}  {fname}")


if __name__ == "__main__":
    main()
