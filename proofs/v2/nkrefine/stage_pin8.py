#!/usr/bin/env python3
"""Stage V2-PIN-8 raw Aeneas emissions into sibling namespaces (AspisV2Pin8,
AspisV2ProverPin8, AspisV2ClientPin8) after verifying every raw SHA-256 digest
against docs/v2-128/pin24/pin24-raw-lean.sha256.

Only the module imports, namespace header/footer, and the three changed struct
definitions (PoolV1PairForestMasterV1, AuthenticatedAsq8Accounts, and
PairInputNoteWitness24) are staged; every function body is bit-for-bit identical
to the pinned V2-PIN-8 Aeneas emission, and all external declarations are
reused directly from the pinned maincand externals (introducing zero new axioms).
"""

from hashlib import sha256
from pathlib import Path
import re
import sys


def load_expected_hashes(manifest_path: Path) -> dict[str, str]:
    out = {}
    for line in manifest_path.read_text().splitlines():
        line = line.strip()
        if not line:
            continue
        digest, rel = line.split()
        out[rel] = digest
    return out


def verify_and_read(path: Path, expected_sha: str, label: str) -> str:
    data = path.read_bytes()
    actual = sha256(data).hexdigest()
    if actual != expected_sha:
        raise SystemExit(
            f"SHA-256 mismatch for {label} ({path}): expected {expected_sha}, got {actual}"
        )
    return data.decode("utf-8")


def extract_struct_block(text: str, marker: str) -> str:
    idx = text.index(marker)
    # Walk backwards to include doc comment if present
    doc_start = text.rfind("/--", 0, idx)
    if doc_start != -1 and text[doc_start:idx].count("\n\n") == 0:
        start = doc_start
    else:
        start = idx
    # Find end of struct (blank line after fields)
    end = text.find("\n\n", idx)
    if end == -1:
        end = len(text)
    return text[start:end].rstrip() + "\n"


def stage_funs(raw_text: str, old_ns: str, new_ns: str, types_import: str, ext_import: str) -> str:
    old_imp_types = f"public import {old_ns}.Types"
    old_imp_ext = f"public import {old_ns}.FunsExternal"
    old_open_ns = f"namespace {old_ns}"
    old_end_ns = f"end {old_ns}"

    assert raw_text.count(old_imp_types) == 1, f"expected 1 {old_imp_types}"
    assert raw_text.count(old_imp_ext) == 1, f"expected 1 {old_imp_ext}"
    assert raw_text.count(old_open_ns) == 1, f"expected 1 {old_open_ns}"
    assert raw_text.count(old_end_ns) == 1, f"expected 1 {old_end_ns}"

    out = raw_text.replace(old_imp_types, f"public import {types_import}", 1)
    out = out.replace(old_imp_ext, f"public import {ext_import}", 1)
    out = out.replace(
        old_open_ns,
        f"namespace {new_ns}\nopen {old_ns}",
        1,
    )
    out = out.replace(old_end_ns, f"end {new_ns}", 1)
    return out


def main() -> None:
    if len(sys.argv) != 4:
        raise SystemExit(
            "usage: stage_pin8.py <pin24-raw-lean.sha256> <pin8-emit-dir> <dst-src-dir>"
        )
    manifest = Path(sys.argv[1])
    emit_dir = Path(sys.argv[2])
    dst_src = Path(sys.argv[3])

    expected = load_expected_hashes(manifest)

    # 1. Verify raw PIN-8 verifier, prover, and client Lean files
    ver_types_raw = verify_and_read(
        emit_dir / "verifier/emission/raw/AspisV2/Types.lean",
        expected["verifier/raw/AspisV2/Types.lean"],
        "verifier Types.lean",
    )
    ver_funs_raw = verify_and_read(
        emit_dir / "verifier/emission/raw/AspisV2/Funs.lean",
        expected["verifier/raw/AspisV2/Funs.lean"],
        "verifier Funs.lean",
    )
    verify_and_read(
        emit_dir / "verifier/emission/raw/AspisV2/TypesExternal_Template.lean",
        expected["verifier/raw/AspisV2/TypesExternal_Template.lean"],
        "verifier TypesExternal_Template.lean",
    )
    verify_and_read(
        emit_dir / "verifier/emission/raw/AspisV2/FunsExternal_Template.lean",
        expected["verifier/raw/AspisV2/FunsExternal_Template.lean"],
        "verifier FunsExternal_Template.lean",
    )

    prv_types_raw = verify_and_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/Types.lean",
        expected["prover/raw/AspisV2Prover/Types.lean"],
        "prover Types.lean",
    )
    prv_funs_raw = verify_and_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/Funs.lean",
        expected["prover/raw/AspisV2Prover/Funs.lean"],
        "prover Funs.lean",
    )
    verify_and_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/TypesExternal_Template.lean",
        expected["prover/raw/AspisV2Prover/TypesExternal_Template.lean"],
        "prover TypesExternal_Template.lean",
    )
    verify_and_read(
        emit_dir / "prover/emission/raw/AspisV2Prover/FunsExternal_Template.lean",
        expected["prover/raw/AspisV2Prover/FunsExternal_Template.lean"],
        "prover FunsExternal_Template.lean",
    )

    cli_types_raw = verify_and_read(
        emit_dir / "client/raw/AspisV2Client/Types.lean",
        expected["client/raw/AspisV2Client/Types.lean"],
        "client Types.lean",
    )
    cli_funs_raw = verify_and_read(
        emit_dir / "client/raw/AspisV2Client/Funs.lean",
        expected["client/raw/AspisV2Client/Funs.lean"],
        "client Funs.lean",
    )
    verify_and_read(
        emit_dir / "client/raw/AspisV2Client/TypesExternal_Template.lean",
        expected["client/raw/AspisV2Client/TypesExternal_Template.lean"],
        "client TypesExternal_Template.lean",
    )
    verify_and_read(
        emit_dir / "client/raw/AspisV2Client/FunsExternal_Template.lean",
        expected["client/raw/AspisV2Client/FunsExternal_Template.lean"],
        "client FunsExternal_Template.lean",
    )

    # 2. Stage AspisV2Pin8
    d_ver = dst_src / "AspisV2Pin8"
    d_ver.mkdir(parents=True, exist_ok=True)
    master_block = extract_struct_block(
        ver_types_raw,
        "structure aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1",
    )
    asq8_block = extract_struct_block(
        ver_types_raw,
        "structure r1_pool_adapter.AuthenticatedAsq8Accounts",
    )
    ver_types_staged = (
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2.Types\n"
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
        + master_block
        + "\n"
        + asq8_block
        + "\nend AspisV2Pin8\n"
    )
    (d_ver / "Types.lean").write_text(ver_types_staged)
    (d_ver / "Funs.lean").write_text(
        stage_funs(
            ver_funs_raw,
            "AspisV2",
            "AspisV2Pin8",
            "AspisV2Pin8.Types",
            "AspisV2.FunsExternal",
        )
    )

    # 3. Stage AspisV2ProverPin8 (Types identical to AspisV2Prover.Types)
    d_prv = dst_src / "AspisV2ProverPin8"
    d_prv.mkdir(parents=True, exist_ok=True)
    prv_types_staged = (
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2Prover.Types\n"
        "@[expose] public section\n"
        "namespace AspisV2ProverPin8\n"
        "end AspisV2ProverPin8\n"
    )
    (d_prv / "Types.lean").write_text(prv_types_staged)
    (d_prv / "Funs.lean").write_text(
        stage_funs(
            prv_funs_raw,
            "AspisV2Prover",
            "AspisV2ProverPin8",
            "AspisV2ProverPin8.Types",
            "AspisV2Prover.FunsExternal",
        )
    )

    # 4. Stage AspisV2ClientPin8 (adds auth_secret to PairInputNoteWitness24)
    d_cli = dst_src / "AspisV2ClientPin8"
    d_cli.mkdir(parents=True, exist_ok=True)
    witness_block = extract_struct_block(
        cli_types_raw,
        "structure aspis_statement.pool_v1.f5w24_types.PairInputNoteWitness24",
    )
    cli_types_staged = (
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
    (d_cli / "Types.lean").write_text(cli_types_staged)
    cli_ext_staged = (
        "module\n"
        "public import Aeneas\n"
        "public import AspisV2ClientPin8.Types\n"
        "public import AspisV2Client.FunsExternal\n"
        "@[expose] public section\n"
        "open Aeneas Aeneas.Std Result ControlFlow Error\n"
        "set_option linter.dupNamespace false\n"
        "namespace AspisV2ClientPin8\n"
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
    (d_cli / "FunsExternal.lean").write_text(cli_ext_staged)
    (d_cli / "Funs.lean").write_text(
        stage_funs(
            cli_funs_raw,
            "AspisV2Client",
            "AspisV2ClientPin8",
            "AspisV2ClientPin8.Types",
            "AspisV2ClientPin8.FunsExternal",
        )
    )

    print("Staged AspisV2Pin8, AspisV2ProverPin8, AspisV2ClientPin8 (12/12 raw SHA-256 verified).")


if __name__ == "__main__":
    main()
