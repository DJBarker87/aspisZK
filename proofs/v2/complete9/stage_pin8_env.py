#!/usr/bin/env python3
"""Stage the pinned V2-PIN-8 Aeneas translations directly on top of the PIN-7
joint crate layer (AspisV2Pool 25c09b9f, AspisV2 34321ed9 / Types 7d48aec5,
AspisV2Prover 16506334) without mixing PIN-6 translations.

Verifies all 12 raw PIN-8 Lean files against docs/v2-128/pin24/pin24-raw-lean.sha256
and re-exports PIN-7 AspisV2.Types (identical to PIN-8 Types outside doc comments,
matching docs/v2-128/replay/replay_pin8.py).
"""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import shutil
import sys


def load_hashes(path: Path) -> dict[str, str]:
    out: dict[str, str] = {}
    for line in path.read_text().splitlines():
        line = line.strip()
        if line:
            d, rel = line.split()
            out[rel] = d
    return out


def verify_read(path: Path, expected: str, label: str) -> str:
    data = path.read_bytes()
    got = sha256(data).hexdigest()
    if got != expected:
        raise SystemExit(f"SHA-256 mismatch for {label} ({path}): expected {expected}, got {got}")
    return data.decode("utf-8")


def extract_struct_block(text: str, marker: str) -> str:
    idx = text.index(marker)
    doc_start = text.rfind("/--", 0, idx)
    start = doc_start if (doc_start != -1 and text[doc_start:idx].count("\n\n") == 0) else idx
    end = text.find("\n\n", idx)
    if end == -1:
        end = len(text)
    return text[start:end].rstrip() + "\n"


def stage_funs(raw_text: str, old_ns: str, new_ns: str, types_import: str, ext_import: str) -> str:
    old_imp_types = f"public import {old_ns}.Types"
    old_imp_ext = f"public import {old_ns}.FunsExternal"
    old_open = f"namespace {old_ns}"
    old_end = f"end {old_ns}"
    assert raw_text.count(old_imp_types) == 1
    assert raw_text.count(old_imp_ext) == 1
    assert raw_text.count(old_open) == 1
    assert raw_text.count(old_end) == 1
    out = raw_text.replace(old_imp_types, f"public import {types_import}", 1)
    out = out.replace(old_imp_ext, f"public import {ext_import}", 1)
    out = out.replace(old_open, f"namespace {new_ns}\nopen {old_ns}", 1)
    out = out.replace(old_end, f"end {new_ns}", 1)
    return out


def main() -> None:
    if len(sys.argv) != 6:
        raise SystemExit(
            "usage: stage_pin8_env.py <pin24-raw-lean.sha256> <pin8-emit-dir> "
            "<pin7-client-src-dir> <tree16-dir> <dst-src-dir>"
        )
    manifest = Path(sys.argv[1])
    emit_dir = Path(sys.argv[2])
    client7_dir = Path(sys.argv[3])
    tree16_dir = Path(sys.argv[4])
    dst = Path(sys.argv[5])

    expected = load_hashes(manifest)
    ver_funs = verify_read(
        emit_dir / "verifier/emission/raw/AspisV2/Funs.lean",
        expected["verifier/raw/AspisV2/Funs.lean"],
        "verifier Funs.lean",
    )
    verify_read(
        emit_dir / "verifier/emission/raw/AspisV2/Types.lean",
        expected["verifier/raw/AspisV2/Types.lean"],
        "verifier Types.lean",
    )
    verify_read(
        emit_dir / "verifier/emission/raw/AspisV2/TypesExternal_Template.lean",
        expected["verifier/raw/AspisV2/TypesExternal_Template.lean"],
        "verifier TypesExternal_Template.lean",
    )
    verify_read(
        emit_dir / "verifier/emission/raw/AspisV2/FunsExternal_Template.lean",
        expected["verifier/raw/AspisV2/FunsExternal_Template.lean"],
        "verifier FunsExternal_Template.lean",
    )

    prv_funs = verify_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/Funs.lean",
        expected["prover/raw/AspisV2Prover/Funs.lean"],
        "prover Funs.lean",
    )
    verify_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/Types.lean",
        expected["prover/raw/AspisV2Prover/Types.lean"],
        "prover Types.lean",
    )
    verify_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/TypesExternal_Template.lean",
        expected["prover/raw/AspisV2Prover/TypesExternal_Template.lean"],
        "prover TypesExternal_Template.lean",
    )
    verify_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/FunsExternal_Template.lean",
        expected["prover/raw/AspisV2Prover/FunsExternal_Template.lean"],
        "prover FunsExternal_Template.lean",
    )

    cli_types = verify_read(
        emit_dir / "client/raw/AspisV2Client/Types.lean",
        expected["client/raw/AspisV2Client/Types.lean"],
        "client Types.lean",
    )
    cli_funs = verify_read(
        emit_dir / "client/raw/AspisV2Client/Funs.lean",
        expected["client/raw/AspisV2Client/Funs.lean"],
        "client Funs.lean",
    )
    verify_read(
        emit_dir / "client/raw/AspisV2Client/TypesExternal_Template.lean",
        expected["client/raw/AspisV2Client/TypesExternal_Template.lean"],
        "client TypesExternal_Template.lean",
    )
    verify_read(
        emit_dir / "client/raw/AspisV2Client/FunsExternal_Template.lean",
        expected["client/raw/AspisV2Client/FunsExternal_Template.lean"],
        "client FunsExternal_Template.lean",
    )

    # 1. AspisV2Pin8 (re-exports PIN-7 AspisV2.Types 7d48aec5, matching replay_pin8.py)
    d_ver = dst / "AspisV2Pin8"
    d_ver.mkdir(parents=True, exist_ok=True)
    (d_ver / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2.Types\n"
        "@[expose] public section\n"
        "namespace AspisV2Pin8\n"
        "end AspisV2Pin8\n"
    )
    (d_ver / "Funs.lean").write_text(
        stage_funs(ver_funs, "AspisV2", "AspisV2Pin8", "AspisV2Pin8.Types", "AspisV2.FunsExternal")
    )

    # 2. AspisV2ProverPin8
    d_prv = dst / "AspisV2ProverPin8"
    d_prv.mkdir(parents=True, exist_ok=True)
    (d_prv / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Prover.Types\n"
        "@[expose] public section\n"
        "namespace AspisV2ProverPin8\n"
        "end AspisV2ProverPin8\n"
    )
    (d_prv / "Funs.lean").write_text(
        stage_funs(prv_funs, "AspisV2Prover", "AspisV2ProverPin8", "AspisV2ProverPin8.Types", "AspisV2Prover.FunsExternal")
    )

    # 3. AspisV2Client (PIN-7 R13 client 83aeeae3)
    d_c7 = dst / "AspisV2Client"
    d_c7.mkdir(parents=True, exist_ok=True)
    for fname in ("TypesExternal.lean", "Types.lean", "FunsExternal.lean", "Funs.lean"):
        shutil.copyfile(client7_dir / fname, d_c7 / fname)

    # 4. AspisV2ClientPin8 (R16 client d9787e0d)
    d_cli = dst / "AspisV2ClientPin8"
    d_cli.mkdir(parents=True, exist_ok=True)
    witness_block = extract_struct_block(
        cli_types,
        "structure aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24",
    )
    (d_cli / "Types.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Client.Types\n"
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
        "namespace AspisV2ClientPin8\n"
        "open AspisV2Client\n\n"
        + witness_block
        + "\nend AspisV2ClientPin8\n"
    )
    (d_cli / "FunsExternal.lean").write_text(
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2ClientPin8.Types\n"
        "public import AspisV2Client.FunsExternal\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "namespace AspisV2ClientPin8\n"
        "abbrev core.array.iter.IntoIter := @AspisV2Client.core.array.iter.IntoIter\n"
        "abbrev Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter := @AspisV2Client.Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter\n"
        "abbrev core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next := @AspisV2Client.core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next\n"
        "abbrev core.option.Option.and_then := @AspisV2Client.core.option.Option.and_then\n"
        "protected abbrev Array.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.Array.Insts.ZeroizeZeroize.zeroize\n"
        "protected abbrev zeroize.Zeroize.Blanket.zeroize := @AspisV2Client.zeroize.Zeroize.Blanket.zeroize\n"
        "protected abbrev zeroize.Zeroizing.new := @AspisV2Client.zeroize.Zeroizing.new\n"
        "protected abbrev zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize := @AspisV2Client.zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize\n"
        "protected abbrev zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref\n"
        "protected abbrev zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref := @AspisV2Client.zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref\n"
        "protected noncomputable abbrev core.sync.atomic.compiler_fence := @AspisV2Client.core.sync.atomic.compiler_fence\n"
        "protected noncomputable abbrev alloc.collections.btree.set.BTreeSet.insert := @AspisV2Client.alloc.collections.btree.set.BTreeSet.insert\n"
        "end AspisV2ClientPin8\n"
    )
    (d_cli / "Funs.lean").write_text(
        stage_funs(cli_funs, "AspisV2Client", "AspisV2ClientPin8", "AspisV2ClientPin8.Types", "AspisV2ClientPin8.FunsExternal")
    )

    # 5. AspisTree16 (R16 split-key tree 69a40d87)
    d_t16 = dst / "AspisTree16"
    d_t16.mkdir(parents=True, exist_ok=True)
    for fname in ("Types.lean", "FunsExternal.lean", "Funs.lean"):
        p = tree16_dir / fname
        if p.exists():
            shutil.copyfile(p, d_t16 / fname)

    print("Staged pure PIN-7/PIN-8 crate sources (zero PIN-6 translations).")


if __name__ == "__main__":
    main()
