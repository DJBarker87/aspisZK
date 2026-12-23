#!/usr/bin/env python3
"""Byte-reproducible V2-PIN-5 faithful core externals for clientproof8.

Replaces three opaque pure, total core standard-library axioms in the
hand-supplied PIN-5 externals with faithful definitions:
  - `core.result.Result.is_err` in `AspisV2/FunsExternal.lean` (pattern match)
  - `core.num.U8.reverse_bits` and `core.num.U32.reverse_bits` in
    `AspisV2Prover/FunsExternal.lean` (bit-level `BitVec.ofFn` reversal)
and updates `AspisV2Client/FunsExternal.lean` so all three forward as
computable `protected abbrev` aliases to `_root_.*`.

Every Aeneas-generated `Types.lean` and `Funs.lean` across `AspisV2`,
`AspisV2Prover`, and `AspisV2Client` remains byte-identical to its pinned
V2-PIN-5 / V2-PIN-5R5 hash.
"""
from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
CP7_EXTERNALS = V2 / "clientproof7" / "externals.py"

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

EXPECTED_CLIENT_GEN = {
    "Types.lean": "c599b5061106b7cd2c9ec1fa0d602473de41b4ca05a14ada4be31acc9126e7d0",
    "Funs.lean": "dd53cea737fcbf5d69d37506cb7166d2fb2ab2134fe8bfe9b5cf02dce7a83d6c",
}

REVERSE_BITS_HELPER = """
/-- Pure bit-level reversal of an arbitrary-width `BitVec`: bit `i` of the
output equals bit `(w - 1 - i)` of the input, matching Rust's
`core::num::{u8,u32}::reverse_bits`. -/
def reverseBitsBv {w : Nat} (x : BitVec w) : BitVec w :=
  BitVec.ofFn fun i => x.getLsbD (w - 1 - i.val)
"""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_dir(src_dir: Path, expected: dict[str, str], label: str) -> None:
    for fname, exp in expected.items():
        p = src_dir / fname
        got = sha256_file(p)
        if got != exp:
            raise RuntimeError(f"{label} hash mismatch for {p}: got {got}, expected {exp}")


def generate_v2(pin5_src: Path, out_v2: Path) -> dict[str, str]:
    in_dir = pin5_src / "AspisV2"
    verify_dir(in_dir, EXPECTED_V2_IN, "PIN5_BASE AspisV2")
    out_v2.mkdir(parents=True, exist_ok=True)
    for fname in ("TypesExternal.lean", "Types.lean", "Funs.lean"):
        (out_v2 / fname).write_bytes((in_dir / fname).read_bytes())

    text = (in_dir / "FunsExternal.lean").read_text()
    pat = r"^axiom\s+(core\.result\.Result\.is_err\b.*?)(?=\n\n)"
    body = "fun r => match r with\n  | .Ok _ => ok false\n  | .Err _ => ok true"
    text, count = re.subn(
        pat, lambda m: "def " + m.group(1) + " :=\n  " + body, text, flags=re.M | re.S
    )
    if count != 1:
        raise RuntimeError(f"Expected 1 axiom core.result.Result.is_err, found {count}")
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
    for fname in ("TypesExternal.lean", "Types.lean", "Funs.lean"):
        (out_prover / fname).write_bytes((in_dir / fname).read_bytes())

    text = (in_dir / "FunsExternal.lean").read_text()
    anchor = "open AspisV2Prover\n"
    if anchor not in text:
        raise RuntimeError("Missing `open AspisV2Prover` in AspisV2Prover/FunsExternal.lean")
    text = text.replace(anchor, anchor + REVERSE_BITS_HELPER, 1)

    replacements = {
        "core.num.U8.reverse_bits": "fun x => ok ⟨reverseBitsBv x.bv⟩",
        "core.num.U32.reverse_bits": "fun x => ok ⟨reverseBitsBv x.bv⟩",
    }
    for name, body in replacements.items():
        pat = r"^axiom\s+(" + re.escape(name) + r"\b.*?)(?=\n\n)"
        text, count = re.subn(
            pat, lambda m: "def " + m.group(1) + " :=\n  " + body, text, flags=re.M | re.S
        )
        if count != 1:
            raise RuntimeError(f"Expected 1 axiom {name}, found {count}")
    (out_prover / "FunsExternal.lean").write_text(text)

    for fname in ("Types.lean", "Funs.lean"):
        assert sha256_file(out_prover / fname) == EXPECTED_PROVER_IN[fname]
    return {
        f"AspisV2Prover/{fname}": sha256_file(out_prover / fname)
        for fname in ("TypesExternal.lean", "Types.lean", "FunsExternal.lean", "Funs.lean")
    }


def generate_client(raw_client_dir: Path, out_client: Path) -> dict[str, str]:
    subprocess.run(
        [sys.executable, "-B", str(CP7_EXTERNALS), str(raw_client_dir), str(out_client)],
        check=True,
    )
    fe_path = out_client / "FunsExternal.lean"
    text = fe_path.read_text()
    for name in (
        "core.num.U8.reverse_bits",
        "core.num.U32.reverse_bits",
        "core.result.Result.is_err",
    ):
        old = f"protected noncomputable abbrev {name} := @_root_.{name}"
        new = f"protected abbrev {name} := @_root_.{name}"
        if old not in text:
            raise RuntimeError(f"Expected forwarding abbrev for {name} in {fe_path}")
        text = text.replace(old, new, 1)
    fe_path.write_text(text)

    for fname, exp in EXPECTED_CLIENT_GEN.items():
        assert sha256_file(out_client / fname) == exp
    return {
        f"AspisV2Client/{fname}": sha256_file(out_client / fname)
        for fname in ("TypesExternal.lean", "Types.lean", "FunsExternal.lean", "Funs.lean")
    }


def generate_all(
    pin5_src: Path, raw_client_dir: Path, out_base_src: Path, out_client_src: Path
) -> dict[str, str]:
    hashes: dict[str, str] = {}
    hashes.update(generate_v2(pin5_src, out_base_src / "AspisV2"))
    hashes.update(generate_prover(pin5_src, out_base_src / "AspisV2Prover"))
    hashes.update(generate_client(raw_client_dir, out_client_src / "AspisV2Client"))
    return hashes


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--check", action="store_true", help="Verify deterministic hashes against existing outputs.")
    ap.add_argument("pin5_src", type=Path, help="Read-only PIN5_BASE/src directory.")
    ap.add_argument("raw_client_dir", type=Path, help="Raw pinned AspisV2Client emission directory.")
    ap.add_argument("out_base_src", type=Path, help="Output src dir for AspisV2 and AspisV2Prover.")
    ap.add_argument("out_client_src", type=Path, help="Output src dir for AspisV2Client.")
    args = ap.parse_args()

    if args.check:
        with tempfile.TemporaryDirectory() as td:
            td_path = Path(td)
            expected = generate_all(
                args.pin5_src, args.raw_client_dir, td_path / "base", td_path / "client"
            )
            for rel, exp in expected.items():
                root = args.out_client_src if rel.startswith("AspisV2Client/") else args.out_base_src
                got = sha256_file(root / rel)
                if got != exp:
                    raise SystemExit(f"MISMATCH {rel}: got {got}, expected {exp}")
            print(f"CHECK OK: all {len(expected)} files match deterministically.")
            for rel, digest in expected.items():
                print(f"  {digest}  {rel}")
        return

    hashes = generate_all(args.pin5_src, args.raw_client_dir, args.out_base_src, args.out_client_src)
    for rel, digest in hashes.items():
        print(f"  {digest}  {rel}")


if __name__ == "__main__":
    main()
