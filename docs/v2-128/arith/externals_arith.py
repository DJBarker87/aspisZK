#!/usr/bin/env python3
"""Byte-reproducible V2-PIN-5 faithful value-only externals for `docs/v2-128/arith/`.

Following the JOINT shared-externals pattern (`docs/v2-128/pin5/joint_externals_pin5.py`
and `docs/v2-128/clientproof8/externals8.py`), this script verifies the pinned V2-PIN-5
inputs, copies every Aeneas-generated `Types.lean` and `Funs.lean` byte-for-byte unchanged
(`323ccaad...` for `AspisV2`, `6dd16b61...` for `AspisV2Prover`), and gives faithful Lean
definitions ONLY in the hand-supplied external files for the 13 value-only Rust standard
library contracts in `RustStdLib` (no allocation-success claims):

  In `AspisV2/FunsExternal.lean`:
    - `core.result.Result.is_err`
    - `core.iter.traits.iterator.Iterator.any.default`

  In `AspisV2Prover/TypesExternal.lean`:
    - `zeroize.Zeroizing` (transparent single-field wrapper structure)

  In `AspisV2Prover/FunsExternal.lean`:
    - `Array.Insts.CoreCmpPartialOrdArray.lt`
    - `core.num.U8.reverse_bits`, `core.num.U32.reverse_bits`
    - `core.ops.range.Range.contains`
    - `core.slice.Slice.sort_unstable` (`List.mergeSort`)
    - `alloc.vec.Vec.truncate`, `alloc.vec.Vec.clear`, `alloc.vec.Vec.dedup`
    - `Array.Insts.ZeroizeZeroize.zeroize`, `zeroize.Zeroize.Blanket.zeroize`
    - `zeroize.Zeroizing.{new,zeroize,as_ref,deref}`

The three heap-allocation externals (`BTreeSet::{default,insert}`, `Vec::into_boxed_slice`
/ `BoxArray::try_from`, and `Vec::try_reserve_exact`) remain opaque axioms and stay inside
the explicit `HonestDeviceAllocations` premise (owner 19 Dec 2026 rule).
"""
from __future__ import annotations

import argparse
import hashlib
import re
import tempfile
from pathlib import Path

EXPECTED_V2_IN = {
    "TypesExternal.lean": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
    "Types.lean": "7db8c82121895934b7d630f577accd18ff6ee42b09f02d13e2b0e7b67c39fb61",
    "FunsExternal.lean": "85c5228cd0f162fb8d6776dfd987ba3da97436faf6a0a536e7dfa7dce01f2633",
    "Funs.lean": "323ccaadd349a76a41761117a8c6caf779d2ea331595fe5d1160915d8f02828d",
}

EXPECTED_PROVER_IN = {
    "TypesExternal.lean": "be54bc8eba92930072de6c0902c89ea5d76412ff2d6e21973015b0291c8fefbb",
    "Types.lean": "00040b7f2cbe7e177edb67e1c04bb3f0179045e17b1316f69f7e999b8d465d38",
    "FunsExternal.lean": "4c6946127afad0d86990607cc45bed8a944e022df91fe159a5979da12cb69327",
    "Funs.lean": "6dd16b61185fdb73cca750831a60d80c6e7f320bc8902b3c3356f377c46113d8",
}

PROVER_HELPERS = """
/-- Pure bit-level reversal of an arbitrary-width `BitVec`: bit `i` of the
output equals bit `(w - 1 - i)` of the input, matching Rust's
`core::num::{u8,u32}::reverse_bits`. -/
def reverseBitsBv {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofFn fun i => x.getLsbD (w - 1 - i.val)

/-- Pure lexicographic `<` on lists using `core.cmp.PartialOrd.partial_cmp`,
matching Rust's `core::array::{impl PartialOrd<[T; N]> for [T; N]}::lt`. -/
def arrayLexLt {T : Type _} (inst : core.cmp.PartialOrd T T) : List T → List T → Result Bool
  | [], [] => ok false
  | [], _ :: _ => ok true
  | _ :: _, [] => ok false
  | x :: xs, y :: ys => do
    let o ← inst.partial_cmp x y
    match o with
    | some .lt => ok true
    | some .eq => arrayLexLt inst xs ys
    | some .gt => ok false
    | none => ok false

/-- Total `≤` boolean extracted from `core.cmp.Ord.cmp` for `List.mergeSort`. -/
noncomputable def leOfRustOrd {T : Type _} (inst : core.cmp.Ord T) (x y : T) : Bool :=
  @decide (inst.cmp x y ≠ ok .gt) (Classical.propDecidable _)

/-- Monadic adjacent deduplication on lists with a length bound, matching
Rust's `alloc::vec::Vec::dedup` (`alloc/src/vec/mod.rs:3802`). -/
def listDedupBy {T : Type _} (eq : T → T → Result Bool) :
    (xs : List T) → Result { ys : List T // ys.length ≤ xs.length }
  | [] => ok ⟨[], Nat.le_refl 0⟩
  | [a] => ok ⟨[a], Nat.le_refl 1⟩
  | a :: b :: rest => do
    let same ← eq a b
    let tl ← listDedupBy eq (b :: rest)
    if same then ok ⟨tl.val, Nat.le_trans tl.property (Nat.le_succ _)⟩
    else ok ⟨a :: tl.val, Nat.succ_le_succ tl.property⟩

/-- Length-preserving monadic map for `Array.Insts.ZeroizeZeroize.zeroize`. -/
def mapMWithLen {T : Type _} (f : T → Result T) :
    (xs : List T) → Result { ys : List T // ys.length = xs.length }
  | [] => ok ⟨[], rfl⟩
  | x :: xs => do
    let y ← f x
    let ys ← mapMWithLen f xs
    ok ⟨y :: ys.val, congrArg Nat.succ ys.property⟩
"""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_dir(src_dir: Path, expected: dict[str, str], label: str) -> None:
    for fname, exp in expected.items():
        p = src_dir / fname
        got = sha256_file(p)
        if got != exp:
            raise RuntimeError(f"{label} hash mismatch for {p}: got {got}, expected {exp}")


def replace_axiom(text: str, name: str, body: str, noncomputable: bool = False) -> str:
    pat = r"^axiom\s+(" + re.escape(name) + r"\b.*?)(?=\n\n|\Z)"
    prefix = "noncomputable def " if noncomputable else "def "
    text, count = re.subn(
        pat, lambda m: prefix + m.group(1) + " :=\n  " + body, text, flags=re.M | re.S
    )
    if count != 1:
        raise RuntimeError(f"Expected 1 axiom {name}, found {count}")
    return text


def generate_v2(pin5_src: Path, out_v2: Path) -> dict[str, str]:
    in_dir = pin5_src / "AspisV2"
    verify_dir(in_dir, EXPECTED_V2_IN, "PIN5_BASE AspisV2")
    out_v2.mkdir(parents=True, exist_ok=True)
    for fname in ("TypesExternal.lean", "Types.lean", "Funs.lean"):
        (out_v2 / fname).write_bytes((in_dir / fname).read_bytes())

    text = (in_dir / "FunsExternal.lean").read_text()
    text = replace_axiom(
        text,
        "core.result.Result.is_err",
        "fun r => match r with\n  | .Ok _ => ok false\n  | .Err _ => ok true",
    )
    text = replace_axiom(
        text,
        "core.iter.traits.iterator.Iterator.any.default",
        "fun s f =>\n"
        "    loop (fun (st : Self × F) => do\n"
        "      let (a, t) ← IteratorInst.next st.1\n"
        "      match a with\n"
        "      | none => Result.ok (ControlFlow.done (false, t))\n"
        "      | some x =>\n"
        "        let (b, g) ← opsfunctionFnMutFTupleClause0_ItemBoolInst.call_mut st.2 x\n"
        "        if b then Result.ok (ControlFlow.done (true, t)) else Result.ok (ControlFlow.cont (t, g))) (s, f)",
    )
    (out_v2 / "FunsExternal.lean").write_text(text)

    for fname in ("Types.lean", "Funs.lean"):
        assert sha256_file(out_v2 / fname) == EXPECTED_V2_IN[fname]
    return {
        f"AspisV2/{fname}": sha256_file(out_v2 / fname)
        for fname in ("TypesExternal.lean", "Types.lean", "FunsExternal.lean", "Funs.lean")
    }


def generate_prover(pin5_src: Path, out_prover: Path) -> dict[str, str]:
    in_dir = pin5_src / "AspisV2Prover"
    verify_dir(in_dir, EXPECTED_PROVER_IN, "PIN5_BASE AspisV2Prover")
    out_prover.mkdir(parents=True, exist_ok=True)
    for fname in ("Types.lean", "Funs.lean"):
        (out_prover / fname).write_bytes((in_dir / fname).read_bytes())

    # TypesExternal.lean: transparent single-field wrapper for zeroize::Zeroizing<Z>
    te_text = (in_dir / "TypesExternal.lean").read_text()
    old_z = "axiom zeroize.Zeroizing (Z : Type _) : Type"
    new_z = "structure zeroize.Zeroizing (Z : Type _) where\n  val : Z"
    if te_text.count(old_z) != 1:
        raise RuntimeError("Expected 1 `axiom zeroize.Zeroizing` in AspisV2Prover/TypesExternal.lean")
    te_text = te_text.replace(old_z, new_z, 1)
    (out_prover / "TypesExternal.lean").write_text(te_text)

    # FunsExternal.lean: 14 pure value-only stdlib/zeroize definitions
    fe_text = (in_dir / "FunsExternal.lean").read_text()
    anchor = "open AspisV2Prover\n"
    if anchor not in fe_text:
        raise RuntimeError("Missing `open AspisV2Prover` in AspisV2Prover/FunsExternal.lean")
    fe_text = fe_text.replace(anchor, anchor + PROVER_HELPERS, 1)

    replacements = {
        "Array.Insts.CoreCmpPartialOrdArray.lt":
            "fun a b => arrayLexLt cmpPartialOrdInst a.val b.val",
        "core.num.U8.reverse_bits":
            "fun x => ok ⟨reverseBitsBv x.bv⟩",
        "core.num.U32.reverse_bits":
            "fun x => ok ⟨reverseBitsBv x.bv⟩",
        "core.ops.range.Range.contains":
            "fun r x => do\n"
            "    let b ← cmpPartialOrdInst1.le r.start x\n"
            "    if b then cmpPartialOrdInst2.lt x r.«end» else ok false",
        "core.slice.Slice.sort_unstable":
            "fun s => ok (Slice.from (s.val.mergeSort (leOfRustOrd cmpOrdInst))\n"
            "    (Nat.le_trans (List.mergeSort_perm _ _).length_eq.le s.property))",
        "alloc.vec.Vec.truncate":
            "fun v n => ok (alloc.vec.Vec.from (v.val.take n.val)\n"
            "    (by rw [List.length_take]; exact Nat.le_trans (Nat.min_le_right _ _) v.property))",
        "alloc.vec.Vec.clear":
            "fun _ => ok (alloc.vec.Vec.new T)",
        "alloc.vec.Vec.dedup":
            "fun v => do\n"
            "    let res ← listDedupBy corecmpPartialEqInst.eq v.val\n"
            "    ok (alloc.vec.Vec.from res.val (Nat.le_trans res.property v.property))",
        "Array.Insts.ZeroizeZeroize.zeroize":
            "fun a => do\n"
            "    let res ← mapMWithLen ZeroizeInst.zeroize a.val\n"
            "    ok (Array.make N res.val (res.property.trans a.property))",
        "zeroize.Zeroize.Blanket.zeroize":
            "fun _ => DefaultIsZeroesInst.coredefaultDefaultInst.default",
        "zeroize.Zeroizing.new":
            "fun x => ok ⟨x⟩",
        "zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize":
            "fun x => do\n"
            "    let y ← ZeroizeInst.zeroize x.val\n"
            "    ok ⟨y⟩",
        "zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref":
            "fun x => coreconvertAsRefInst.as_ref x.val",
        "zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref":
            "fun x => ok x.val",
    }
    for name, body in replacements.items():
        fe_text = replace_axiom(fe_text, name, body, noncomputable=(name == "core.slice.Slice.sort_unstable"))
    (out_prover / "FunsExternal.lean").write_text(fe_text)

    for fname in ("Types.lean", "Funs.lean"):
        assert sha256_file(out_prover / fname) == EXPECTED_PROVER_IN[fname]
    return {
        f"AspisV2Prover/{fname}": sha256_file(out_prover / fname)
        for fname in ("TypesExternal.lean", "Types.lean", "FunsExternal.lean", "Funs.lean")
    }


def generate_all(pin5_src: Path, out_base_src: Path) -> dict[str, str]:
    hashes: dict[str, str] = {}
    hashes.update(generate_v2(pin5_src, out_base_src / "AspisV2"))
    hashes.update(generate_prover(pin5_src, out_base_src / "AspisV2Prover"))
    return hashes


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="Verify deterministic hashes against OUT_BASE_SRC.")
    ap.add_argument("pin5_src", type=Path, help="Read-only PIN5_BASE/src directory.")
    ap.add_argument("out_base_src", type=Path, help="Output src directory for AspisV2 and AspisV2Prover.")
    args = ap.parse_args()

    if args.check:
        with tempfile.TemporaryDirectory() as td:
            expected = generate_all(args.pin5_src, Path(td))
            for rel, exp in expected.items():
                got = sha256_file(args.out_base_src / rel)
                if got != exp:
                    raise SystemExit(f"MISMATCH {rel}: got {got}, expected {exp}")
            print(f"CHECK OK: all {len(expected)} files match deterministically.")
            for rel, digest in expected.items():
                print(f"  {digest}  {rel}")
        return

    hashes = generate_all(args.pin5_src, args.out_base_src)
    for rel, digest in hashes.items():
        print(f"  {digest}  {rel}")


if __name__ == "__main__":
    main()
