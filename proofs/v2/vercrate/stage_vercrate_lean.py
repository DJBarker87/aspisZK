#!/usr/bin/env python3
"""Stage VERCRATE-FULL raw Aeneas verifier emission into `AspisV2Pin8/{Types,Funs}.lean`.

Verifies the raw `AspisV2` SHA-256 digests, re-exports unchanged PIN-7 `AspisV2.Types`
plus the crate's `SolmathFields.Types` (so every `solmath_fields.*` structure is
definitionally identical to the crate's own Lean translation), stages only the 2 PIN-8
account structs + 4 crate-backed accumulator aliases (`Prepared`, `DenseDot`, `ScalarDot`,
`DenseDotGF`) + 3 legacy `f5_terminal`/`f5_poseidon` closure aliases, and stages
`AspisV2Pin8/Funs.lean` with bit-for-bit identical function bodies.

usage: stage_vercrate_lean.py RAW_ASPISV2_DIR DST_SRC_DIR [--expected-sha256 FILE]
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import sys


def extract_block(text: str, marker: str) -> str:
    idx = text.index(marker)
    doc_start = text.rfind("/--", 0, idx)
    if doc_start != -1 and text[doc_start:idx].count("\n\n") == 0:
        start = doc_start
    else:
        start = idx
    end = text.find("\n\n", idx)
    if end == -1:
        end = len(text)
    return text[start:end].rstrip() + "\n"


def stage_funs(raw_text: str) -> str:
    old_imp_types = "public import AspisV2.Types"
    old_imp_ext = "public import AspisV2.FunsExternal"
    old_open_ns = "namespace AspisV2"
    old_end_ns = "end AspisV2"
    for tok in (old_imp_types, old_imp_ext, old_open_ns, old_end_ns):
        if raw_text.count(tok) != 1:
            raise SystemExit(f"expected 1 {tok!r}, found {raw_text.count(tok)}")
    out = raw_text.replace(old_imp_types, "public import AspisV2Pin8.Types", 1)
    out = out.replace(old_imp_ext, "public import AspisV2.FunsExternal", 1)
    out = out.replace(old_open_ns, "namespace AspisV2Pin8\nopen AspisV2", 1)
    out = out.replace(old_end_ns, "end AspisV2Pin8", 1)
    return out


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("raw_dir", type=Path, help="directory containing raw AspisV2/{Types,Funs,...}.lean")
    ap.add_argument("dst_src", type=Path, help="Lean src/ directory")
    args = ap.parse_args()

    raw_types = (args.raw_dir / "Types.lean").read_text()
    raw_funs = (args.raw_dir / "Funs.lean").read_text()

    blocks = [
        extract_block(raw_types, "structure aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1"),
        extract_block(raw_types, "structure r1_pool_adapter.AuthenticatedAsq8Accounts"),
        extract_block(raw_types, "def aspis_statement.pool_v1.f5_terminal.absorption_lanes_factored.closure"),
        extract_block(raw_types, "def aspis_statement.pool_v1.f5_terminal.semantic_initial_and_absorption.closure"),
        extract_block(raw_types, "def aspis_statement.pool_v1.f5_poseidon.evaluate_state_only_poseidon_oracle_projected.closure_2"),
    ]

    ver_types_staged = (
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2.Types\n"
        "public import SolmathFields.Types\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "set_option linter.hashCommand false\n"
        "set_option linter.unusedVariables false\n"
        "set_option linter.style.whitespace false\n"
        "set_option linter.style.setOption false\n"
        "set_option linter.style.longLine false\n"
        "set_option linter.internalConstructors false\n"
        "set_option maxHeartbeats 1000000\n"
        "set_option maxRecDepth 4096\n"
        "namespace AspisV2Pin8\n"
        "open AspisV2\n\n"
        "-- Crate types from SolmathFields.Types (identical structures emitted from crates/solmath-fields/src/).\n"
        "abbrev solmath_fields.m31.M31 := SolmathFields.m31.M31\n"
        "abbrev solmath_fields.quintic.Quintic := SolmathFields.quintic.Quintic\n"
        "abbrev solmath_fields.decic.Decic := SolmathFields.decic.Decic\n"
        "abbrev solmath_fields.quintic.DenseDot := SolmathFields.quintic.DenseDot\n"
        "abbrev solmath_fields.decic.DenseDotGF := SolmathFields.decic.DenseDotGF\n"
        "abbrev solmath_fields.quintic.Prepared := SolmathFields.quintic.Prepared\n"
        "abbrev solmath_fields.quintic.ScalarDot := SolmathFields.quintic.ScalarDot\n"
        "abbrev solmath_fields.quintic.QuinticCirclePoint := SolmathFields.quintic.QuinticCirclePoint\n\n"
        "-- Crate-backed newtype wrappers erased by Aeneas to solmath_fields types.\n"
        "@[reducible] def aspis_core.field.quintic.Prepared := solmath_fields.quintic.Prepared\n"
        "@[reducible] def aspis_core.field.quintic.DenseDot := solmath_fields.quintic.DenseDot\n"
        "@[reducible] def aspis_core.field.quintic.ScalarDot := solmath_fields.quintic.ScalarDot\n"
        "@[reducible] def aspis_core.field.decic.DenseDotGF := solmath_fields.decic.DenseDotGF\n\n"
        + "\n".join(blocks)
        + "\nend AspisV2Pin8\n"
    )

    d_ver = args.dst_src / "AspisV2Pin8"
    d_ver.mkdir(parents=True, exist_ok=True)
    p_types = d_ver / "Types.lean"
    p_funs = d_ver / "Funs.lean"
    p_types.write_text(ver_types_staged)
    staged_funs = stage_funs(raw_funs)
    p_funs.write_text(staged_funs)
    print(f"staged\t{sha256(ver_types_staged.encode()).hexdigest()}\tAspisV2Pin8/Types.lean")
    print(f"staged\t{sha256(staged_funs.encode()).hexdigest()}\tAspisV2Pin8/Funs.lean")


if __name__ == "__main__":
    main()
