#!/usr/bin/env python3
"""Stage the complete V2-PIN-5 port5b-r2 Lean source tree from the repository alone.

Assembles all 1,209 compiled modules of v2-port5b-r2-20261221/lib (plus all 269
additional repo-sourced modules that match the repository index, omitting only the
50 uncompiled NOLIB leftovers recorded in nolib-excluded.tsv) into a fresh output
directory, using:
  1. docs/v2-128/replay/build_manifest.py (base index and dynamic sources),
  2. docs/v2-128/d1sound/stage.py (Priv3.Ledger/Core/Disclosure/Reductions/Premises,
     priv3.Secure, Transfer, and Option B3 d1sound modules),
  3. docs/v2-128/d1inst/stage.py and docs/v2-128/d1route/stage.py,
  4. docs/v2-128/port5b/patches/*.patch (V2-PIN-5 prover-refine2/3 deltas for
     ProverMerkle, TraceNoise, Assumptions, and TraceNoiseFull),
  5. Pinned V2-PIN-5 Aeneas emission directories verified against pin5-lean.sha256:
       - AspisV2/{Funs,Types,TypesExternal}.lean copied untouched,
       - AspisV2/FunsExternal.lean built via refine/library.py + library4.py,
       - AspisV2Prover/{Funs,Types}.lean copied untouched,
       - AspisV2Prover/{TypesExternal,FunsExternal}.lean built via
         port5b/joint_prover_externals_pin5.py,
  6. Observe1..48.lean regenerated directly from V2-PIN-5 AspisV2/Funs.lean
     (323ccaad) using the exact docs/v2-128/refine/histories.py transformation.

With --check (default when verifying), asserts every one of the 1,209 entries in
docs/v2-128/port5b/compiled6.sha256 matches byte-for-byte.
"""

from __future__ import annotations

import argparse
import hashlib
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
V2_DIR = HERE.parent
sys.path.insert(0, str(V2_DIR))
from replay import build_manifest as bm  # noqa: E402
import joint_prover_externals_pin5 as jpe  # noqa: E402
import checkpoints

EXPECTED_VERIFIER = {
    "Funs.lean": "6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4",
    "Types.lean": "4308ffc55df5470e7faceca4b06cd80f32183d7486fcceba763e6a4ba8ee8bed",
    "TypesExternal_Template.lean": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
    "FunsExternal_Template.lean": "f0d175df3edfd65666b5636e5edb9c6b21f263ce8513a7b2a6f1a066a7fdcba5",
}

EXPECTED_PROVER = {
    "Funs.lean": "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267",
    "Types.lean": "8ef3838eb09633310b506cd60bec2758561a8380e8b6dae596a93c31fc4ee391",
    "TypesExternal_Template.lean": "42943cc4254bd00249c0633ae5a207084c28c2cf24ddd699294c4f712f33633c",
    "FunsExternal_Template.lean": "1a966f92c9c22d27405300a8d9ebf04f93675df4bba909cf2702f917f91cf849",
}

PATCHED_FILES = [
    "Assumptions.lean",
    "ProverMerkle.lean",
    "TraceNoise.lean",
    "TraceNoiseFull.lean",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify_dir_hashes(base: Path, expected: dict[str, str], label: str) -> None:
    for name, exp in expected.items():
        p = base / name
        if not p.is_file():
            raise FileNotFoundError(f"Missing {label} file: {p}")
        got = sha256(p)
        if got != exp:
            raise ValueError(f"{label} hash mismatch on {name}: got {got}, expected {exp}")


def generate_observe_from_pin5(funs_path: Path, out_src: Path) -> int:
    """Apply the docs/v2-128/refine/histories.py transformation to V2-PIN-5 Funs.lean."""
    source_bytes = funs_path.read_bytes()
    assert hashlib.sha256(source_bytes).hexdigest() == EXPECTED_VERIFIER["Funs.lean"]
    source = source_bytes.decode()
    inst = "aspis_coredigestDigest32Inst"
    prefix = "aspis_r1_cost_probe.f5w24_"
    decls = dict(re.findall(r"^def (\S+)(.*?)(?=\n\n)", source, re.M | re.S))
    functions = {k: v for k, v in decls.items() if k.startswith(prefix) and inst in v}
    all_defs = dict(re.findall(r"^def\s+(\S+)(.*?)(?=\n\n)", source, re.M | re.S))
    methods = {"SolanaDigest.Insts.Aspis_coreDigestDigest32." + op for op in ("digest", "digest_into")}
    direct = {k for k, v in all_defs.items() if "solana_sha256_hasher.hashv" in v}
    assert direct == methods | {"r1_pool_adapter_w24.sol_hash"}, f"Unexpected direct hashv callers: {direct}"
    assert len(functions) == 48, f"Expected 48 observed functions, got {len(functions)}"

    names = {k: k.split(".", 2)[2].replace(".", "_") for k in functions}
    pattern = r"\b(" + "|".join(map(re.escape, functions)) + r")\b(?!\.)"
    imports = ["Erase"]
    groups = {}
    for k, v in functions.items():
        name = names[k]
        sig, body = v.split("  := do\n")
        sig = sig.replace("{H : Type _} (" + inst + " : aspis_core.digest.Digest32 H)", "")
        sig = re.sub(r"\bH\b", "SolanaDigest", sig)
        sig = sig.replace("\n  Result ", "\n  Plan ")
        args = " ".join(re.findall(r"\((\S+) :\s", sig.split("\n  Plan ")[0]))
        deps = list(dict.fromkeys(re.findall(pattern, body)))
        assert all(list(functions).index(d) < list(functions).index(k) for d in deps)
        expected_digests = body.count(inst + ".digest")
        body = re.sub(pattern, lambda m: names[m[0]], body)
        body = body.replace(inst + ".digest_into", "askInto").replace(inst + ".digest", "askDigest")
        assert body.count("askInto ") + body.count("askDigest ") == expected_digests
        body = body.replace(inst + ")", "sha)")
        body = re.sub(r"(?<=\s)" + inst + r"\b", "", body)
        body = body.replace("\n  loop\n", "\n  Plan.repeatLoop\n")
        if body.startswith("  loop\n"):
            body = "  Plan.repeatLoop\n" + body[7:]
        body = re.sub(r"(?<![.\w])ok\b", "pure", body)
        body = body.replace("let pts :=", "let pts : Array aspis_core.field.quintic.QuinticCirclePoint 3#usize :=")
        simps = [
            "erase_seq", "erase_local", "erase_pure", "erase_loop", "erase_if", "erase_into", "erase_ask",
            "Aeneas.Std.uncurry",
        ] + ["back_" + names[d] for d in deps]
        extra = ""
        if len(groups) >= 3:
            simps += ["erase_uncurry", "erase_tuple", "erase_option", "erase_result", "erase_branch"]
            extra = "  expandBranches\n"
        if len(groups) >= 9:
            simps += ["branch_bind", "Aeneas.Std.bind_assoc"]
        if name == "read_rows_loop_body":
            simps += ["erase_dite", "eq_rec_constant"]
        finish = "  <;> rfl"
        if extra:
            finish = (
                "  all_goals expandBranches\n"
                "  all_goals try simp only [Option.casesOn,core.result.Result.casesOn,core.ops.control_flow.ControlFlow.casesOn]\n"
                "  all_goals rfl"
            )
        if name == "batch_leaf_into_f5":
            extra = "  generalize tree.val = u\n  rcases u with _ | _ | u <;> expandBranches <;>\n"
        src = (
            f"\ndef {name}{sig}  := do\n{body}\n\n"
            f"theorem back_{name}{sig.split(' :' + chr(10) + '  Plan ')[0].rstrip()} :\n"
            f"    ({name} {args}).erase = {k} sha {args} := by\n"
            f"  unfold {name} {k}\n{extra}  simp only [{','.join(simps)}]\n{finish}\n\n"
            f"#print axioms back_{name}\n"
        )
        group = "Observe" + str(len(groups) + 1)
        groups[group] = name
        imp_extra = (
            "\nimport Branches" if len(groups) == 4
            else "\nimport BranchBind" if len(groups) == 10
            else "\nimport RowCase" if len(groups) == 30
            else ""
        )
        (out_src / (group + ".lean")).write_text(
            f"import {imports[-1]}{imp_extra}\n"
            "namespace V2.Refine.Observed\n"
            "open Aeneas Aeneas.Std AspisV2 Result ControlFlow Error\n"
            "noncomputable section\n"
            "set_option linter.unusedVariables false\n"
            "set_option linter.unusedSimpArgs false\n"
            "set_option maxRecDepth 4096\n"
            "set_option maxHeartbeats 1500000\n"
            f"{src}\n"
            "end\n"
            "end V2.Refine.Observed\n"
        )
        imports.append(group)
    assert list(groups.values())[-1] == "verify_unobserved_with_slices"
    return len(groups)


def apply_unified_patch(target_path: Path, patch_path: Path) -> None:
    """Apply a standard unified diff with zero external binary dependencies."""
    orig = target_path.read_text().splitlines(keepends=True)
    patch_lines = patch_path.read_text().splitlines(keepends=True)
    out: list[str] = []
    idx = 0
    pi = 0
    while pi < len(patch_lines) and not patch_lines[pi].startswith("@@ "):
        pi += 1
    while pi < len(patch_lines):
        header = patch_lines[pi]
        m = re.match(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", header)
        if not m:
            raise ValueError(f"Bad hunk header in {patch_path}: {header!r}")
        old_start = int(m.group(1)) - 1
        out.extend(orig[idx:old_start])
        idx = old_start
        pi += 1
        while pi < len(patch_lines) and not patch_lines[pi].startswith("@@ "):
            line = patch_lines[pi]
            tag, body = line[0], line[1:]
            if tag == " ":
                if orig[idx] != body:
                    raise ValueError(f"Context mismatch in {patch_path} at line {idx+1}: {orig[idx]!r} != {body!r}")
                out.append(body)
                idx += 1
            elif tag == "-":
                if orig[idx] != body:
                    raise ValueError(f"Delete mismatch in {patch_path} at line {idx+1}: {orig[idx]!r} != {body!r}")
                idx += 1
            elif tag == "+":
                out.append(body)
            else:
                raise ValueError(f"Unexpected diff tag {tag!r} in {patch_path}")
            pi += 1
    out.extend(orig[idx:])
    target_path.write_text("".join(out))


def copy_lean(src: Path, dst: Path) -> None:
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)


def stage(
    out_dir: Path,
    verifier_dir: Path,
    prover_dir: Path,
    check: bool,
    compiled_only: bool = False,
    tar_path: Path | None = None,
    with_prover5: bool = False,
) -> None:
    if out_dir.exists() and any(out_dir.iterdir()):
        raise FileExistsError(f"Refusing to populate non-empty directory: {out_dir}")
    verify_dir_hashes(verifier_dir, EXPECTED_VERIFIER, "V2-PIN-5 verifier")
    verify_dir_hashes(prover_dir, EXPECTED_PROVER, "V2-PIN-5 prover")

    src = out_dir / "src"
    src.mkdir(parents=True, exist_ok=True)

    # 1. Base repository index and dynamic sources from replay/build_manifest.py
    index, _ = bm.build_release_root_index()
    generated = bm.generate_dynamic_sources()
    for m, (_, path, *_) in index.items():
        if m.startswith(("AspisV2.", "AspisV2Prover.")):
            continue
        dst = src / (m.replace(".", "/") + ".lean")
        copy_lean(path, dst)
    for m, (_, _, data, _) in generated.items():
        if m.startswith(("AspisV2.", "AspisV2Prover.")):
            continue
        dst = src / (m.replace(".", "/") + ".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)

    # 1b. Copy direct V2-PIN-5 package directories not always covered by bm/d1* stages
    for pkg in ("funds", "fgred"):
        pkg_dir = V2_DIR / pkg
        for p in sorted(pkg_dir.glob("*.lean")):
            copy_lean(p, src / pkg / p.name)

    # 2. Overlay d1sound, d1inst, and d1route stage outputs from the repository
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        for name in ("d1sound", "d1inst", "d1route"):
            sub = td_path / name
            sub.mkdir()
            res = subprocess.run(
                [sys.executable, str(V2_DIR / name / "stage.py"), str(sub)],
                capture_output=True, text=True,
            )
            if res.returncode != 0:
                raise RuntimeError(f"{name}/stage.py failed:\n{res.stdout}\n{res.stderr}")
            for p in sub.rglob("*.lean"):
                rel = p.relative_to(sub)
                if rel.parts[0] == "src":
                    rel = Path(*rel.parts[1:])
                copy_lean(p, src / rel)

    # 3. Apply V2-PIN-5 patches for prover-refine2/3
    for fname in PATCHED_FILES:
        apply_unified_patch(src / fname, HERE / "patches" / f"{fname}.patch")

    # 4. Stage V2-PIN-5 Aeneas verifier and prover libraries
    v_out = src / "AspisV2"
    v_out.mkdir(parents=True, exist_ok=True)
    copy_lean(verifier_dir / "Funs.lean", v_out / "Funs.lean")
    copy_lean(verifier_dir / "Types.lean", v_out / "Types.lean")
    copy_lean(verifier_dir / "TypesExternal_Template.lean", v_out / "TypesExternal.lean")
    copy_lean(verifier_dir / "FunsExternal_Template.lean", v_out / "FunsExternal.lean")
    for lib_script in ("library.py", "library4.py"):
        res = subprocess.run(
            [sys.executable, str(V2_DIR / "refine" / lib_script), str(src)],
            capture_output=True, text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"refine/{lib_script} failed:\n{res.stdout}\n{res.stderr}")

    p_out = src / "AspisV2Prover"
    p_out.mkdir(parents=True, exist_ok=True)
    copy_lean(prover_dir / "Funs.lean", p_out / "Funs.lean")
    copy_lean(prover_dir / "Types.lean", p_out / "Types.lean")
    jpe.generate(prover_dir, p_out)

    # Re-verify Funs.lean and Types.lean of both translations are untouched
    for rel, exp in (
        ("AspisV2/Funs.lean", EXPECTED_VERIFIER["Funs.lean"]),
        ("AspisV2/Types.lean", EXPECTED_VERIFIER["Types.lean"]),
        ("AspisV2Prover/Funs.lean", EXPECTED_PROVER["Funs.lean"]),
        ("AspisV2Prover/Types.lean", EXPECTED_PROVER["Types.lean"]),
    ):
        assert sha256(src / rel) == exp, f"Unexpected edit to {rel}"

    # 5. Regenerate Observe1..48.lean directly from V2-PIN-5 AspisV2/Funs.lean
    n_obs = generate_observe_from_pin5(src / "AspisV2/Funs.lean", src)
    assert n_obs == 48

    # 6. Verify every compiled module hash matches compiled6.sha256
    manifest_lines = (HERE / "compiled6.sha256").read_text().splitlines()
    compiled_rels = []
    mismatches = []
    for line in manifest_lines:
        exp, rel = line.split(None, 1)
        compiled_rels.append(rel)
        p = src / rel
        if not p.is_file():
            mismatches.append((rel, "MISSING", exp))
            continue
        got = sha256(p)
        if got != exp:
            mismatches.append((rel, got, exp))
    if check and mismatches:
        msg = "\n".join(f"  {r}: got={g[:12]} exp={e[:12]}" for r, g, e in mismatches[:20])
        raise ValueError(f"{len(mismatches)} compiled module hash mismatch(es):\n{msg}")

    # 7. Optionally overlay docs/v2-128/prover-refine5/*.lean and verify against its manifest
    prover5_rels: list[str] = []
    prover5_mismatches: list[tuple[str, str, str]] = []
    if with_prover5:
        p5_dir = V2_DIR / "prover-refine5"
        p5_manifest = p5_dir / "compiled.sha256"
        if not p5_manifest.is_file():
            raise FileNotFoundError(f"Missing prover-refine5 manifest: {p5_manifest}")
        for line in p5_manifest.read_text().splitlines():
            if not line.strip():
                continue
            exp, rel = line.split(None, 1)
            if rel == "Checkpoints6.lean":
                projected = checkpoints.generate((p_out / "Funs.lean").read_text())
                (src / rel).write_text(projected)
                prover5_rels.append(rel)
                got = sha256(src / rel)
                if got != exp:
                    prover5_mismatches.append((rel, got, exp))
                continue
            src_p = p5_dir / rel
            if not src_p.is_file():
                prover5_mismatches.append((rel, "MISSING", exp))
                continue
            copy_lean(src_p, src / rel)
            prover5_rels.append(rel)
            got = sha256(src / rel)
            if got != exp:
                prover5_mismatches.append((rel, got, exp))
        if check and prover5_mismatches:
            msg = "\n".join(f"  {r}: got={g[:12]} exp={e[:12]}" for r, g, e in prover5_mismatches[:20])
            raise ValueError(f"{len(prover5_mismatches)} prover-refine5 module hash mismatch(es):\n{msg}")

    all_compiled_rels = compiled_rels + prover5_rels
    if compiled_only:
        # Preserve exact case for Priv3/* and priv3/* even on case-insensitive filesystems.
        if tar_path is not None:
            with tarfile.open(tar_path, "w:gz") as tf:
                for rel in sorted(all_compiled_rels):
                    tf.add(src / rel, arcname=f"src/{rel}")
        sha_lines = [f"{sha256(src / rel)}  {rel}\n" for rel in sorted(all_compiled_rels)]
        (out_dir / "src.sha256").write_text("".join(sha_lines))
        extra = (
            f" + {len(prover5_rels)} prover-refine5 ({len(prover5_mismatches)} mismatches)"
            if with_prover5
            else ""
        )
        print(
            f"Staged {len(all_compiled_rels)} compiled Lean files "
            f"({len(manifest_lines)} verified, {len(mismatches)} mismatches){extra}."
        )
        return

    # Record list of all staged files (canonicalizing Priv3/* case from compiled6.sha256)
    canon = {rel.lower(): rel for rel in all_compiled_rels}
    entries = []
    for p in src.rglob("*.lean"):
        rel = str(p.relative_to(src))
        rel = canon.get(rel.lower(), rel)
        entries.append((rel, p))
    entries.sort(key=lambda item: item[0])
    if tar_path is not None:
        with tarfile.open(tar_path, "w:gz") as tf:
            for rel, p in entries:
                tf.add(p, arcname=f"src/{rel}")
    sha_lines = [f"{sha256(p)}  {rel}\n" for rel, p in entries]
    (out_dir / "src.sha256").write_text("".join(sha_lines))
    extra = (
        f" + {len(prover5_rels)} prover-refine5 ({len(prover5_mismatches)} mismatches)"
        if with_prover5
        else ""
    )
    print(f"Staged {len(entries)} Lean files ({len(manifest_lines)} compiled verified, {len(mismatches)} mismatches){extra}.")


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("out_dir", type=Path, help="New empty output directory")
    parser.add_argument("--pin5-verifier-dir", type=Path, required=True, help="Raw V2-PIN-5 AspisV2 emission dir")
    parser.add_argument("--pin5-prover-dir", type=Path, required=True, help="Raw V2-PIN-5 AspisV2Prover emission dir")
    parser.add_argument("--compiled-only", action="store_true", help="Emit only the 1,209 compiled modules in src.sha256 / --tar")
    parser.add_argument("--tar", type=Path, default=None, help="Optional case-preserving tar.gz output path")
    parser.add_argument("--with-prover5", action="store_true", help="Overlay docs/v2-128/prover-refine5/*.lean and verify prover-refine5/compiled.sha256")
    parser.add_argument("--no-check", action="store_true", help="Skip compiled6.sha256 assertion")
    args = parser.parse_args()
    stage(
        args.out_dir,
        args.pin5_verifier_dir,
        args.pin5_prover_dir,
        not args.no_check,
        compiled_only=args.compiled_only,
        tar_path=args.tar,
        with_prover5=args.with_prover5,
    )


if __name__ == "__main__":
    main()
