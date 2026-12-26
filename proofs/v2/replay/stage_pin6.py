#!/usr/bin/env python3
"""Stage the REPLAY6 V2-PIN-6 Lean closure and isolated coupling lanes.

Main unified tree (single LEAN_PATH, fresh empty object directory):
  1. stage_pin5.stage_all (REPLAY5 base + RESERVE updates in prover-refine5 and prover7)
       AspisV2 (6449e344), AspisV2Prover (16506334), AspisV2Pool (3083671b),
       port5b, funds10, compose, prover7..prover9, b3replay, compose4.
  2. compose5 (with real PIN-5 ELF digests via compose6/snapshot.py) and compose6.
  3. prover10, prover11 (incl. RESERVE Ops11.lean), prover12, prover13 (Compression13),
     and prover14 (incl. RESERVE Regions14.lean, all generators, chunks.tsv verified).

Excludes docs/v2-128/coupling6/ (under concurrent active edits on another branch).

Coupling overlay lanes (each staged in its own directory with its own fresh lib/
to avoid the Running.lean collision with refine/Running.lean and the in-place
mutations performed by coupling3/stage.py):
  - coupling  : ComposeCoupled.loggedPrivacy + retry5/Driver.lean
  - coupling3 : coupling2 + coupling3 consecutive-mask transport + PrivacyBits
  - coupling5 : coupling4 + coupling5 R3 wallet/driver equality + RoundRead
"""

from __future__ import annotations

import argparse
import hashlib
import os
import shutil
import subprocess
import sys
from pathlib import Path

REPLAY_DIR = Path(__file__).resolve().parent
V2_DIR = REPLAY_DIR.parent

EXCLUDED_DIRS = ("coupling6",)

PROVER10_GENERATORS = ("salt", "frames")
PROVER11_GENERATORS = ("layout", "hashes", "prefix", "arithmetic", "coefficients", "relations")
PROVER12_GENERATORS = ("reflect", "lanes", "weights", "seeds", "domain", "geometry", "project", "cubic", "opening")
PROVER14_GENERATORS = (
    ("generate", True),
    ("port", True),
    ("transcript", False),
    ("data", False),
    ("folds", False),
    ("numeric", False),
    ("challenges", False),
    ("records", False),
    ("terminal", False),
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(cmd: list[str], cwd: Path | None = None, env: dict[str, str] | None = None) -> None:
    res = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(
            f"Command failed ({res.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{res.stdout}\nSTDERR:\n{res.stderr}"
        )


def _gen_algebra11(src: Path) -> None:
    """Replicate prover11/arithmetic.py reading TIDY10-renamed iff/Pin5Algebra*.lean.

    Pin5AlgebraData/Pin5AlgebraCore differ from the pre-TIDY10 Pin3Algebra* files
    only in import lines and doc comments (commit 910ff83f98f); verify their current
    SHA-256 hashes before slicing the exact same definitions and lemmas.
    """
    data_p = src / "iff/Pin5AlgebraData.lean"
    core_p = src / "iff/Pin5AlgebraCore.lean"
    exp_data = "1def64d685ad1497e4892435b8844b93ae3eaf37e5737a92f37f8e0e66f3f33c"
    exp_core = "e984a948cc882d70bfbfbc3989dbeef188b6197940aef07728e69b1af3d981d4"
    if sha256(data_p) != exp_data:
        raise ValueError(f"Pin5AlgebraData hash mismatch: {sha256(data_p)} != {exp_data}")
    if sha256(core_p) != exp_core:
        raise ValueError(f"Pin5AlgebraCore hash mismatch: {sha256(core_p)} != {exp_core}")
    data = data_p.read_text()
    core = core_p.read_text()

    def part(i: int, j: int) -> str:
        return "".join(core.splitlines(True)[i - 1 : j])

    out = (
        """import Reads11
import DecicProduct
import Basis
namespace V2.Prover11.Arith
open V2.Sound V2.Sound.RO V2.Sound.RO.Exchange V2.ProverRefine2
open V2.Refine (root5 root2 basis5)
open scoped Classical V2.Sound.Concrete
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
def pNat : ℕ := 2147483647
"""
        + data[data.index("abbrev FNat") : data.index("def readFNat")]
        + part(39, 62) + part(72, 79) + part(84, 98) + part(107, 109)
        + part(119, 124) + part(131, 138) + part(218, 223)
        + part(244, 291).replace("RO.reduce bF", "RO.reduce sampleBasis").replace("rw [reduce_basis]; ", "")
        + """
#print axioms evalG_gMul
#print axioms evalG_gMulF
#print axioms evalF_reduceFNat
end
end V2.Prover11.Arith
"""
    )
    (src / "Algebra11.lean").write_text(out)


def stage_main(
    out_dir: Path,
    verifier_raw: Path,
    prover_raw: Path,
    pool_raw: Path,
    check: bool = True,
) -> dict[str, Path]:
    sys.path.insert(0, str(REPLAY_DIR))
    import stage_pin5

    info = stage_pin5.stage_all(out_dir, verifier_raw, prover_raw, pool_raw, check=check)
    out_dir = info["out_dir"]
    src = info["src"]

    # 2. compose5 (real PIN-5 ELF digests from compose6/evidence) + compose6
    run([sys.executable, "-B", str(V2_DIR / "compose6/snapshot.py"), str(src)], cwd=out_dir)
    c6_dst = src / "compose6"
    c6_dst.mkdir(parents=True, exist_ok=True)
    for p in sorted((V2_DIR / "compose6").glob("*.lean")):
        shutil.copyfile(p, c6_dst / p.name)
    run([sys.executable, "-B", str(V2_DIR / "compose6/codecs.py"), str(src)], cwd=out_dir)

    # 3. prover10, prover11, prover12, prover13, prover14
    for pkg, gens in (
        ("prover10", PROVER10_GENERATORS),
        ("prover11", PROVER11_GENERATORS),
        ("prover12", PROVER12_GENERATORS),
    ):
        for p in sorted((V2_DIR / pkg).glob("*.lean")):
            shutil.copyfile(p, src / p.name)
        for gen in gens:
            if pkg == "prover11" and gen == "arithmetic":
                _gen_algebra11(src)
                continue
            script = str(V2_DIR / f"{pkg}/{gen}.py")
            run([sys.executable, "-B", script, "src"], cwd=out_dir)
            run([sys.executable, "-B", script, "src", "--check"], cwd=out_dir)

    shutil.copyfile(V2_DIR / "prover13/Compression13.lean", src / "Compression13.lean")
    for p in sorted((V2_DIR / "prover14").glob("*.lean")):
        shutil.copyfile(p, src / p.name)
    # prover14/check.sh omits `-R src`, so QueryWords14.lean names private helpers
    # with a `src.TranscriptAndOodRefine prefix. Normalize it for `-R <work>/src`
    # without modifying prover14/QueryWords14.lean (SHA-pinned in prover14/runs14.tsv).
    qw14 = src / "QueryWords14.lean"
    old_qw = "mkPrivateNameCore `src.TranscriptAndOodRefine"
    new_qw = "mkPrivateNameCore `TranscriptAndOodRefine"
    qw14_txt = qw14.read_text()
    if old_qw not in qw14_txt:
        raise ValueError("QueryWords14.lean missing expected `src.TranscriptAndOodRefine private name")
    qw14.write_text(qw14_txt.replace(old_qw, new_qw, 1))
    for gen, has_check in PROVER14_GENERATORS:
        script = str(V2_DIR / f"prover14/{gen}.py")
        run([sys.executable, "-B", script, "src"], cwd=out_dir)
        if has_check:
            run([sys.executable, "-B", script, "src", "--check"], cwd=out_dir)

    # Verify generated chunks.tsv matches committed prover14/chunks.tsv byte-for-byte.
    gen_chunks = out_dir / "chunks.tsv"
    exp_chunks = V2_DIR / "prover14/chunks.tsv"
    if gen_chunks.read_bytes() != exp_chunks.read_bytes():
        raise RuntimeError(
            f"Generated chunks.tsv differs from prover14/chunks.tsv: "
            f"{sha256(gen_chunks)} != {sha256(exp_chunks)}"
        )

    # Verify excluded directories never appear anywhere in staged src/.
    for ex in EXCLUDED_DIRS:
        if (src / ex).exists():
            raise RuntimeError(f"Excluded directory appeared in staged tree: {src / ex}")

    return {"out_dir": out_dir, "src": src}


def stage_coupling_lane(lane: str, out_dir: Path, main_src: Path) -> Path:
    """Stage one isolated coupling overlay lane (coupling, coupling3, or coupling5)."""
    if out_dir.exists() and any(out_dir.iterdir()):
        raise FileExistsError(f"Refusing to populate non-empty lane directory: {out_dir}")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_dir = out_dir.resolve()
    main_src = main_src.resolve()
    src = out_dir / "src"
    src.mkdir(parents=True, exist_ok=True)

    if lane == "coupling":
        shutil.copyfile(V2_DIR / "retry5/Driver.lean", src / "Driver.lean")
        for p in sorted((V2_DIR / "coupling").glob("*.lean")):
            shutil.copyfile(p, src / p.name)
        run([sys.executable, "-B", str(V2_DIR / "coupling/stage.py")], cwd=out_dir)
    elif lane == "coupling3":
        shutil.copyfile(V2_DIR / "retry5/Driver.lean", src / "Driver.lean")
        for p in sorted((V2_DIR / "coupling").glob("*.lean")):
            shutil.copyfile(p, src / p.name)
        run([sys.executable, "-B", str(V2_DIR / "coupling/stage.py")], cwd=out_dir)
        run([sys.executable, "-B", str(V2_DIR / "coupling2/lift.py"), str(main_src), str(src)], cwd=out_dir)
        run([sys.executable, "-B", str(V2_DIR / "coupling3/stage.py")], cwd=out_dir)
        c3_env = dict(os.environ, PROVER_CACHE=str(main_src.parent))
        run([sys.executable, "-B", str(V2_DIR / "coupling3/geometry.py")], cwd=out_dir, env=c3_env)
    elif lane == "coupling5":
        shutil.copyfile(V2_DIR / "retry5/Driver.lean", src / "Driver.lean")
        for name in ("Seed", "Parametric", "Running", "Stopping", "ClientRun", "Adaptive"):
            shutil.copyfile(V2_DIR / f"coupling/{name}.lean", src / f"{name}.lean")
        for name in ("Capacity", "ReservationGap"):
            shutil.copyfile(V2_DIR / f"coupling4/{name}.lean", src / f"{name}.lean")
        run([sys.executable, "-B", str(V2_DIR / "coupling/stage.py")], cwd=out_dir)
        for p in sorted((V2_DIR / "coupling5").glob("*.lean")):
            shutil.copyfile(p, src / p.name)
        # Extract RoundRead.lean from main_src (Wait: coupling5/parts.py pins pre-RESERVE Prover4Base).
        # Copy the exact wire/hiding ranges directly when Prover4Base is already built in main_lib.
        try:
            run([sys.executable, "-B", str(V2_DIR / "coupling5/parts.py"), str(main_src.parent)], cwd=out_dir)
        except RuntimeError as exc:
            # Record exact drift in RoundRead extraction and keep going so lane replay isolates it.
            (out_dir / "parts_drift.txt").write_text(str(exc))
            wire = (main_src / "WireAssemblyPart1.lean").read_text().splitlines(keepends=True)
            hr = (main_src / "HidingElimRefine.lean").read_text().splitlines(keepends=True)
            parts = [
                wire[16:29], hr[104:111], wire[90:100], wire[343:362],
                wire[372:376], wire[469:592], wire[1357:1390],
            ]
            (src / "RoundRead.lean").write_text(
                "import Prover4Base\n"
                + "\n".join("".join(s) for s in parts)
                + "\n#print axioms finish_relation_round_g_refines\nend\nend V2.ProverRefine4\n"
            )
    else:
        raise ValueError(f"Unknown lane: {lane}")

    return src


def main() -> int:
    ap = argparse.ArgumentParser(description="Stage REPLAY6 V2-PIN-6 Lean closure and coupling lanes.")
    ap.add_argument("out_dir", type=Path, help="Fresh empty output directory")
    ap.add_argument("--verifier-raw", type=Path, required=True)
    ap.add_argument("--prover-raw", type=Path, required=True)
    ap.add_argument("--pool-raw", type=Path, required=True)
    ap.add_argument("--no-check", action="store_true")
    ap.add_argument("--with-lanes", action="store_true", help="Also stage coupling, coupling3, coupling5 sibling dirs")
    args = ap.parse_args()

    info = stage_main(args.out_dir, args.verifier_raw, args.prover_raw, args.pool_raw, check=not args.no_check)
    n_main = sum(1 for _ in info["src"].rglob("*.lean"))
    print(f"Staged REPLAY6 main tree: {n_main} .lean files in {info['src']} (excluded: {', '.join(EXCLUDED_DIRS)})")
    if args.with_lanes:
        parent = info["out_dir"].parent
        base = info["out_dir"].name
        for lane in ("coupling", "coupling3", "coupling5"):
            lane_src = stage_coupling_lane(lane, parent / f"{base}-{lane}", info["src"])
            n_lane = sum(1 for _ in lane_src.rglob("*.lean"))
            drift = " (parts_drift.txt recorded)" if (lane_src.parent / "parts_drift.txt").is_file() else ""
            print(f"Staged lane {lane}: {n_lane} .lean files in {lane_src}{drift}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
