#!/usr/bin/env python3
"""Stage the unified V2-PIN-6 Lean closure into a fresh directory.

Layers, in deterministic order, all targeting V2-PIN-6 exclusively (verifier
AspisV2/Funs.lean 6449e344, prover AspisV2Prover/Funs.lean 16506334, Pool
AspisV2Pool/Funs.lean 3083671b; zero PIN-2/PIN-3/PIN-4 translations):

  1. docs/v2-128/port5b/stage.py --with-prover5
       1,209 compiled port5b modules + 32 prover-refine5 modules, including
       AspisV2 (6449e344), AspisV2Prover (16506334), Observe1..48 regenerated
       from AspisV2/Funs.lean (6449e344), lean436, bchlink, campaign, refine
       (REFINE9/10 including iff/Pin5*, OnlineRoots/Slices/Reports, Forward,
       Audit), patched prover-refine2/3, redirect/redirect2, multirho, model,
       priv3/Priv3, d1sound, d1inst, d1route, funds, and fgred.
  2. docs/v2-128/compose/stage_funds10.py
       AspisV2Pool (3083671b) coexisting with both AspisV2 and AspisV2Prover,
       funds2/{RuntimeRows24,MarkerUniqueness24,VaultCustody24},
       funds5/{Outer,Handlers}, 17 f10/* modules, and compose/*.lean.
  3. docs/v2-128/prover7, prover8, and prover9 overlays and generators.
  4. docs/v2-128/compose/{interfaces,serial}.py overlays.
  5. docs/v2-128/b3replay/{Blob,FixtureBlobs}.lean and compose4/stage.py.
  6. Elaboration-time V2-PIN-6 binary chain fixtures placed at
     <out_dir>/b3replay/chain-fixtures/ so src/{fwd8,iff}/../../b3replay/...
     resolves cleanly.

Explicitly excludes docs/v2-128/compose5/ and docs/v2-128/prover10/ (under
concurrent active edits on separate branches).
"""

from __future__ import annotations

import argparse
import hashlib
import shutil
import subprocess
import sys
from pathlib import Path

REPLAY_DIR = Path(__file__).resolve().parent
V2_DIR = REPLAY_DIR.parent

EXCLUDED_DIRS = ("compose5", "prover10")

PIN5_FIXTURES = [
    ("b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin", "b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.statement.bin"),
    ("b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin", "b3replay/chain-fixtures/step3_withdrawal_C1_to_C2.proof.bin"),
    ("b3replay/chain-fixtures/step2_transfer_A_to_R_C1.statement.bin", "b3replay/chain-fixtures/step2_transfer_A_to_R_C1.statement.bin"),
    ("b3replay/chain-fixtures/step2_transfer_A_to_R_C1.proof.bin", "b3replay/chain-fixtures/step2_transfer_A_to_R_C1.proof.bin"),
]

EXPECTED_PIN5 = {
    "AspisV2/Funs.lean": "6449e344f37fa40dd838a59e187f14f8378429d3a1eeeb17e64a2ec362a7eaa4",
    "AspisV2/Types.lean": "4308ffc55df5470e7faceca4b06cd80f32183d7486fcceba763e6a4ba8ee8bed",
    "AspisV2/FunsExternal.lean": "ed9cfbf8bed46192b2c244eed4485c3a374e66e80ee46eaea9e51ec4407c01e0",
    "AspisV2/TypesExternal.lean": "0319aaf1b8ec5368ebb24de525da05a86fb966e625acd8eb0d9086592c6c8910",
    "AspisV2Prover/Funs.lean": "16506334836f688a1e3bd99a3ca924f08222833447f536cc5aeefe4c4549b267",
    "AspisV2Prover/Types.lean": "8ef3838eb09633310b506cd60bec2758561a8380e8b6dae596a93c31fc4ee391",
    "AspisV2Prover/FunsExternal.lean": "4c6946127afad0d86990607cc45bed8a944e022df91fe159a5979da12cb69327",
    "AspisV2Prover/TypesExternal.lean": "be54bc8eba92930072de6c0902c89ea5d76412ff2d6e21973015b0291c8fefbb",
    "AspisV2Pool/Funs.lean": "3083671b9d9586d06f5e50aa433e2d03511bbe4e4b1c9a1d5ab108f6d499de51",
    "AspisV2Pool/Types.lean": "fd4e5c5e2f1a636624d36cdae6c43b17d6161632c1983e096008453d9a515c27",
}

PROVER8_GENERATORS = [
    ("encoding", "Encoding"),
    ("record", "Record"),
    ("inputs", "Inputs"),
    ("fill", "Fill"),
    ("balance", "Balance"),
    ("receipt", "Receipt"),
    ("terminal", "Horner"),
    ("suffix", "Suffix"),
    ("pair", "Pair"),
    ("log", "Log"),
    ("wire", "Wire"),
    ("replay", "Core"),
]

PROVER9_GENERATORS = [
    "recording",
    "overlay",
    "lanes",
    "front",
    "withdrawal",
    "final_words",
    "oracle",
]


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd: list[str], cwd: Path | None = None) -> None:
    res = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(f"Command failed ({res.returncode}): {' '.join(cmd)}\n{res.stdout}\n{res.stderr}")


def stage_all(
    out_dir: Path,
    verifier_raw: Path,
    prover_raw: Path,
    pool_raw: Path,
    check: bool = True,
) -> dict[str, Path]:
    if out_dir.exists() and any(out_dir.iterdir()):
        raise FileExistsError(f"Refusing to populate non-empty directory: {out_dir}")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_dir = out_dir.resolve()
    verifier_raw = verifier_raw.resolve()
    prover_raw = prover_raw.resolve()
    pool_raw = pool_raw.resolve()

    # 1. Base V2-PIN-6 stage via port5b/stage.py --with-prover5
    cmd = [
        sys.executable, "-B", str(V2_DIR / "port5b/stage.py"),
        "--with-prover5",
        "--pin5-verifier-dir", str(verifier_raw),
        "--pin5-prover-dir", str(prover_raw),
        str(out_dir),
    ]
    if not check:
        cmd.append("--no-check")
    run(cmd)
    src = out_dir / "src"

    # 2. Coexisting AspisV2Pool (3083671b), funds2, funds5, f10/*, compose/*.lean
    run([
        sys.executable, "-B", str(V2_DIR / "compose/stage_funds10.py"),
        str(src), str(pool_raw), str(verifier_raw),
    ])

    # Verify all ten pinned Aeneas files after coexistence rewrite.
    for rel, exp in EXPECTED_PIN5.items():
        got = sha256(src / rel)
        if got != exp:
            raise ValueError(f"PIN-5 Aeneas mismatch on {rel}: got {got}, expected {exp}")

    # 3. prover7, prover8, prover9 overlays and deterministic generators
    for name in ("Noise7", "Evaluation7", "Contracts7", "Retry7", "Recovered7", "Seeds7", "End7"):
        shutil.copyfile(V2_DIR / f"prover7/{name}.lean", src / f"{name}.lean")
    run([sys.executable, "-B", str(V2_DIR / "prover7/fixture.py"), str(src / "Withdrawal7.lean")], cwd=out_dir)
    run([sys.executable, "-B", str(V2_DIR / "prover7/checkpoint.py"), str(src)], cwd=out_dir)

    for p in sorted((V2_DIR / "prover8").glob("*.lean")):
        shutil.copyfile(p, src / p.name)
    for script, mod in PROVER8_GENERATORS:
        run([sys.executable, "-B", str(V2_DIR / f"prover8/{script}.py"), f"src/{mod}8.lean"], cwd=out_dir)

    for p in sorted((V2_DIR / "prover9").glob("*.lean")):
        shutil.copyfile(p, src / p.name)
    # prover9/check.sh omits `-R src`, so Opening9.lean names the private helper
    # with a `src.MultiproofRefine prefix. Normalize it for `-R <work>/src` without
    # modifying prover9/Opening9.lean (which is SHA-pinned in prover9/runs.tsv).
    opening9 = src / "Opening9.lean"
    old_priv = "Lean.mkPrivateNameCore `src.MultiproofRefine `V2.ProverRefine4.mp_loop1_refines"
    new_priv = "Lean.mkPrivateNameCore `MultiproofRefine `V2.ProverRefine4.mp_loop1_refines"
    opening9_txt = opening9.read_text()
    if old_priv not in opening9_txt:
        raise ValueError("Opening9.lean missing expected src.MultiproofRefine private name")
    opening9.write_text(opening9_txt.replace(old_priv, new_priv, 1))
    for script in PROVER9_GENERATORS:
        run([sys.executable, "-B", str(V2_DIR / f"prover9/{script}.py"), "src"], cwd=out_dir)

    # 4. compose overlays
    run([sys.executable, "-B", str(V2_DIR / "compose/interfaces.py"), "src"], cwd=out_dir)
    run([sys.executable, "-B", str(V2_DIR / "compose/serial.py"), "src/compose/Serial.lean"], cwd=out_dir)

    # 5. b3replay blobs + compose4
    b3_dst = src / "b3replay"
    b3_dst.mkdir(parents=True, exist_ok=True)
    for name in ("Blob.lean", "FixtureBlobs.lean"):
        shutil.copyfile(V2_DIR / f"b3replay/{name}", b3_dst / name)
    run([sys.executable, "-B", str(V2_DIR / "compose4/stage.py"), "src"], cwd=out_dir)

    # 6. Elaboration-time V2-PIN-6 chain fixtures (resolved via src/{fwd8,iff}/../../b3replay/...)
    for repo_rel, stage_rel in PIN5_FIXTURES:
        dst = out_dir / stage_rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(V2_DIR / repo_rel, dst)

    # Sanity check: ensure excluded directories never appear in staged output.
    for ex in EXCLUDED_DIRS:
        if (src / ex).exists():
            raise RuntimeError(f"Excluded directory appeared in staged tree: {src / ex}")

    return {"out_dir": out_dir, "src": src}


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage unified V2-PIN-6 Lean closure.")
    ap.add_argument("out_dir", type=Path, help="Fresh empty output directory")
    ap.add_argument("--verifier-raw", type=Path, required=True, help="Raw V2-PIN-6 AspisV2 emission dir")
    ap.add_argument("--prover-raw", type=Path, required=True, help="Raw V2-PIN-6 AspisV2Prover emission dir")
    ap.add_argument("--pool-raw", type=Path, required=True, help="Raw V2-PIN-6 AspisV2Pool emission dir")
    ap.add_argument("--no-check", action="store_true", help="Skip port5b compiled.sha256 check")
    args = ap.parse_args()
    info = stage_all(args.out_dir, args.verifier_raw, args.prover_raw, args.pool_raw, check=not args.no_check)
    n_files = sum(1 for _ in info["src"].rglob("*.lean"))
    print(f"Staged unified V2-PIN-6 tree: {n_files} .lean files in {info['src']} (excluded: {', '.join(EXCLUDED_DIRS)})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
