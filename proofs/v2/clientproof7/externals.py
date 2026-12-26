#!/usr/bin/env python3
"""Generate unified AspisV2Client/{TypesExternal,FunsExternal}.lean for clientproof7.

Extends `docs/v2-128/pin5/joint_externals_pin5.py --mode client` by also
forwarding `Box.Insts.CoreFmtDebug.fmt` and `Slice.Insts.CoreFmtDebug.fmt`
to `_root_.*` (both reference `Aeneas.Std.core.fmt.{Formatter,Error}` with
identical signatures to `AspisV2Prover/FunsExternal.lean`).

Generated `AspisV2Client/Types.lean` (`785a087e...`) and
`AspisV2Client/Funs.lean` (`83aeeae3...`) remain byte-identical to
`docs/v2-128/xclient6/raw/AspisV2Client/`.
"""
from __future__ import annotations

import hashlib
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
JOINT = V2 / "pin5" / "joint_externals_pin5.py"

EXTRA_FORWARDED_DEBUG_FUNS = (
    "Slice.Insts.CoreFmtDebug.fmt",
    "Box.Insts.CoreFmtDebug.fmt",
)


def sha256_file(p: Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def generate(raw_dir: Path, out_dir: Path) -> dict[str, str]:
    subprocess.run(
        [sys.executable, "-B", str(JOINT), "--mode", "client", str(raw_dir), str(out_dir)],
        check=True,
    )
    fe_path = out_dir / "FunsExternal.lean"
    text = fe_path.read_text()
    for name in EXTRA_FORWARDED_DEBUG_FUNS:
        pat = r"/-- \[[^\n]*\n(?:[^\n]*\n)*?axiom\s+" + re.escape(name) + r"\b.*?(?=\n\n)"
        replacement = f"protected noncomputable abbrev {name} := @_root_.{name}"
        text, count = re.subn(pat, replacement, text, flags=re.M | re.S)
        if count != 1:
            raise RuntimeError(f"Expected 1 occurrence of axiom {name}, found {count}")

    # Match clientproof3/{options,iterator}.py lambda form so `simp only [...]` unfolds directly
    lambda_fixes = [
        (
            """def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTOptionInst : core.ops.function.FnOnce F T (Option U))
  (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x""",
            """def core.option.Option.and_then
  {T : Type _} {U : Type _} {F : Type _}
  (opsfunctionFnOnceFTupleTOptionInst : core.ops.function.FnOnce F T (Option U)) :
  Option T → F → Result (Option U) :=
  fun o f => match o with
    | none => ok none
    | some x => opsfunctionFnOnceFTupleTOptionInst.call_once f x""",
        ),
        (
            """def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} (a : Array T N) :
  Result (core.array.iter.IntoIter T N) :=
  ok a.val""",
            """def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type _} {N : Std.Usize} :
  Array T N → Result (core.array.iter.IntoIter T N) := fun a => ok a.val""",
        ),
        (
            """def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} (it : core.array.iter.IntoIter T N) :
  Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  match (it : List T) with
  | [] => ok (none, it)
  | x :: xs => ok (some x, xs)""",
            """def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type _} {N : Std.Usize} :
  core.array.iter.IntoIter T N → Result ((Option T) × (core.array.iter.IntoIter T N)) :=
  fun it => match (it : List T) with
    | [] => ok (none, it)
    | x :: xs => ok (some x, xs)""",
        ),
    ]
    for old, new in lambda_fixes:
        if old not in text:
            raise RuntimeError(f"Expected local concrete def not found:\n{old[:120]}")
        text = text.replace(old, new, 1)

    fe_path.write_text(text)

    # Confirm generated files remain byte-identical to pinned V2-PIN-5R5 hashes
    expected = {
        "Types.lean": "785a087e8cef25673b5785172fee300e400284b4850f8a7950573ccee3f3f42d",
        "Funs.lean": "83aeeae310a2aec93cdde282f3ee0c0e61c0165247184d70c3e15bef50600bec",
    }
    for fname, exp in expected.items():
        got = sha256_file(out_dir / fname)
        if got != exp:
            raise RuntimeError(f"Hash mismatch for {fname}: {got} != {exp}")

    return {
        fname: sha256_file(out_dir / fname)
        for fname in ("TypesExternal.lean", "FunsExternal.lean", "Types.lean", "Funs.lean")
    }


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit(f"Usage: {sys.argv[0]} RAW_CLIENT_DIR OUT_CLIENT_DIR")
    hashes = generate(Path(sys.argv[1]), Path(sys.argv[2]))
    for fname, digest in hashes.items():
        print(f"  {digest}  {fname}")


if __name__ == "__main__":
    main()
