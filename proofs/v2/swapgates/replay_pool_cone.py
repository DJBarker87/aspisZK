#!/usr/bin/env python3
"""Pool-cone Lean replay script for the solmath-fields full swap on top of V2-PIN-9.

Replays the 7 new swap/crate modules, the 299 modules in the AspisV2Pool cone of
`nkrefine.Single8Code` (`pool8_code`), and `AuditPoolSwap.lean` into a completely
fresh object directory (`<out>/lib`), reusing the 1,669 unchanged `.olean` files
from a verified PIN-9 replay directory strictly read-only via `LEAN_PATH`.

Object-cache isolation rule:
- Never copies into or writes through a symlink into the PIN-9 replay directory.
- Purely unchanged packages (15 packages, 1,534 modules) are added read-only to
  `LEAN_PATH` after `<out>/lib`.
- Mixed packages (9 packages containing 135 unchanged modules and 215 Pool-cone
  modules) are NOT added directly to `LEAN_PATH`; instead, `<out>/reuse-lib` holds
  read-only symlinks exclusively to the 135 digest-verified unchanged `.olean` files,
  so zero stale `.olean` for any of the 299 Pool-cone modules is visible on `LEAN_PATH`.
- All-cone packages (6 packages, 84 modules) and `AspisV2Pool` are excluded from reuse.

DO NOT run this script during swapgates pre-work; run one replay at the
release point (PIN-9 + full swap + deposit cap/pause).
"""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import csv
from graphlib import TopologicalSorter
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

if not __debug__:
    sys.exit("Assertions required")

HERE = Path(__file__).resolve().parent
V2_DIR = HERE.parent
REPO_ROOT = V2_DIR.parent.parent
POOLSWAP_DIR = V2_DIR / "poolswap"
SOLMATH_LEAN = REPO_ROOT / "crates/solmath-fields/proofs/lean"

EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "Mathlib", "Aeneas",
    "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient",
    "ImportGraph", "ProofWidgets", "Cli", "BCHLink", "ArkLib", "BCH",
}

SWAP_NEW_MODULES: list[tuple[str, Path]] = [
    ("SolmathFields.Types", SOLMATH_LEAN / "SolmathFields/Types.lean"),
    ("SolmathFields.Funs", SOLMATH_LEAN / "SolmathFields/Funs.lean"),
    ("Poseidon", SOLMATH_LEAN / "Poseidon.lean"),
    ("poolswap.CratePool", POOLSWAP_DIR / "CratePool.lean"),
    ("poolswap.PoolPermute", POOLSWAP_DIR / "PoolPermute.lean"),
    ("poolswap.PoseidonEquiv", POOLSWAP_DIR / "PoseidonEquiv.lean"),
    ("poolswap.PoseidonEquivPool", POOLSWAP_DIR / "PoseidonEquivPool.lean"),
]

PURE_UNCHANGED_PACKAGES = {
    "AspisTree16", "b3model", "b3rank", "nkwallet/arith", "pin5_base",
    "pin9_emit", "run/arith10", "run/bal10", "run/client", "run/ext10",
    "run/join10", "run/keys12", "run/pin5_above10", "run/pin5_below10",
    "run/vref10",
}


def sha_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strip_lean_comments(text: str) -> str:
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    while i < n:
        if depth == 0 and text[i : i + 2] == "--":
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            if text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def parse_imports(text: str) -> list[str]:
    clean = strip_lean_comments(text)
    return re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z0-9_.']+)", clean, re.M)


def load_tsv(path: Path) -> list[dict[str, str]]:
    with path.open() as fh:
        return list(csv.DictReader(fh, delimiter="\t"))


def load_pin9_selection_map(pin9_out: Path) -> dict[tuple[str, str], tuple[str, str]]:
    """Read `<pin9_out>/selection.tsv` -> (package, module) -> (sha256, rel_root)."""
    out: dict[tuple[str, str], tuple[str, str]] = {}
    for line in (pin9_out / "selection.tsv").read_text().splitlines():
        if not line.strip():
            continue
        pkg, mod, digest, rel_root = line.split("\t")
        out[(pkg, mod)] = (digest, rel_root)
    return out


def verify_and_stage_reuse(
    pin9_out: Path,
    unchanged_rows: list[dict[str, str]],
    reuse_lib: Path,
) -> list[Path]:
    """Verify every one of the 1,669 unchanged modules against the PIN-9 replay cache.

    Returns read-only `LEAN_PATH` entries:
    - `<out>/reuse-lib` containing read-only symlinks to the 135 mixed-package unchanged `.olean`s
    - Direct read-only `lib/` paths for purely unchanged packages (1,534 modules)
    """
    sel_map = load_pin9_selection_map(pin9_out)
    reuse_lib.mkdir(parents=True, exist_ok=True)
    pure_lib_dirs: set[Path] = set()
    staged_mixed = 0
    verified_pure = 0

    for row in unchanged_rows:
        pkg = row["package"]
        mod = row["module"]
        exp_sha = row["sha256"]
        assert (pkg, mod) in sel_map, f"Missing from PIN-9 selection.tsv: {pkg}:{mod}"
        got_sha, rel_root = sel_map[(pkg, mod)]
        assert got_sha == exp_sha, f"Source SHA mismatch for {pkg}:{mod}: {got_sha} != {exp_sha}"
        root_dir = pin9_out / rel_root
        olean = root_dir / "lib" / (mod.replace(".", "/") + ".olean")
        assert olean.is_file(), f"Missing PIN-9 .olean: {olean}"
        if pkg in PURE_UNCHANGED_PACKAGES:
            pure_lib_dirs.add(root_dir / "lib")
            verified_pure += 1
        else:
            dst = reuse_lib / (mod.replace(".", "/") + ".olean")
            dst.parent.mkdir(parents=True, exist_ok=True)
            if dst.exists() or dst.is_symlink():
                dst.unlink()
            dst.symlink_to(olean.resolve())
            staged_mixed += 1

    assert verified_pure + staged_mixed == len(unchanged_rows) == 1669, (verified_pure, staged_mixed)
    return [reuse_lib] + sorted(pure_lib_dirs)


def build_dag(
    cone_rows: list[dict[str, str]],
    pin9_out: Path,
    swap_emit_dir: Path,
    out_src: Path,
) -> tuple[list[str], dict[str, set[str]], dict[str, str]]:
    """Stage the 7 new swap modules + 299 Pool-cone modules into `<out>/src` and validate DAG."""
    sel_map = load_pin9_selection_map(pin9_out)
    sources: dict[str, Path] = {}

    for mod, src in SWAP_NEW_MODULES:
        assert src.is_file(), f"Missing swap module source: {src}"
        sources[mod] = src

    for row in cone_rows:
        pkg = row["package"]
        mod = row["module"]
        exp_sha = row["sha256"]
        if mod == "AspisV2Pool.Types":
            src = swap_emit_dir / "raw/AspisV2Pool/Types.lean"
        elif mod == "AspisV2Pool.Funs":
            src = swap_emit_dir / "raw/AspisV2Pool/Funs.lean"
        elif mod == "funds11.Poseidon24Ref":
            src = POOLSWAP_DIR / "funds11/Poseidon24Ref.lean"
        else:
            got_sha, rel_root = sel_map[(pkg, mod)]
            assert got_sha == exp_sha, f"Cone source SHA mismatch for {pkg}:{mod}: {got_sha} != {exp_sha}"
            src = pin9_out / rel_root / "src" / (mod.replace(".", "/") + ".lean")
            assert sha_file(src) == exp_sha, f"On-disk source SHA mismatch: {src}"
        assert src.is_file(), f"Missing cone source: {src}"
        sources[mod] = src

    assert len(sources) == 7 + 299 == 306, len(sources)

    digests: dict[str, str] = {}
    deps: dict[str, set[str]] = {}
    for mod, src in sources.items():
        dst = out_src / (mod.replace(".", "/") + ".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, dst)
        for binfile in src.parent.glob("*.bin"):
            shutil.copyfile(binfile, dst.parent / binfile.name)
        digests[mod] = sha_file(dst)
        imps = parse_imports(dst.read_text())
        deps[mod] = {
            imp for imp in imps
            if imp.split(".", 1)[0] not in EXTERNAL_ROOTS and imp in sources
        }

    order = list(TopologicalSorter(deps).static_order())
    assert len(order) == 306
    return order, deps, digests


def main() -> int:
    ap = argparse.ArgumentParser(description="Pool-cone Lean replay for PIN-9 + solmath-fields swap.")
    ap.add_argument("--pin9-out", type=Path, required=True, help="Completed REPLAY9 output directory (read-only).")
    ap.add_argument("--swap-emit", type=Path, required=True, help="Directory holding full-swap emit-swap/raw/AspisV2Pool/.")
    ap.add_argument("--out", type=Path, required=True, help="Fresh output directory (must not exist or be empty).")
    ap.add_argument("--workers", type=int, default=3, help="Concurrent capped Lean workers (default 3 -> 24 GiB aggregate cap).")
    ap.add_argument("--check", action="store_true", help="Validate manifests, digests, reuse paths, and DAG without compiling.")
    args = ap.parse_args()

    cone_rows = load_tsv(HERE / "receipts/pool_cone_299.tsv")
    unchanged_rows = load_tsv(HERE / "receipts/pool_unchanged_1669.tsv")
    assert len(cone_rows) == 299 and len(unchanged_rows) == 1669

    out = args.out.resolve()
    out_src = out / "src"
    out_lib = out / "lib"
    out_logs = out / "logs"
    reuse_lib = out / "reuse-lib"
    for d in (out_src, out_lib, out_logs, reuse_lib):
        assert not d.is_symlink()
        d.mkdir(parents=True, exist_ok=True)
    (out / "lakefile.toml").write_text('name = "poolswap_cone"\n')

    reuse_paths = verify_and_stage_reuse(args.pin9_out.resolve(), unchanged_rows, reuse_lib)
    order, deps, digests = build_dag(cone_rows, args.pin9_out.resolve(), args.swap_emit.resolve(), out_src)
    print(f"Validated Pool-cone DAG: {len(order)} modules to compile (7 new + 299 cone), 1,669 reused read-only.")
    if args.check:
        return 0

    aeneas = Path(os.environ["AENEAS_LEAN"])
    bchlink = Path(os.environ["BCHLINK_LIB"])
    tail = [
        bchlink,
        aeneas / ".lake/build/lib/lean",
        *sorted(aeneas.glob(".lake/packages/*/.lake/build/lib/lean")),
    ]
    lean_path = ":".join(map(str, [out_lib] + reuse_paths + tail))
    scope = [
        "systemd-run", "--user", "--scope", "-q",
        "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
    ]

    def compile_one(mod: str) -> bool:
        p = mod.replace(".", "/")
        obj = out_lib / (p + ".olean")
        log = out_logs / (p + ".log")
        tm = out_logs / (p + ".time")
        for f in (obj, log, tm):
            f.parent.mkdir(parents=True, exist_ok=True)
        with log.open("wb") as fh:
            res = subprocess.run(
                scope + [
                    "/usr/bin/time", "-o", str(tm),
                    "-f", mod + "\t%x\t%e\t%M\t%W\t" + digests[mod],
                    "env", "LEAN_PATH=" + lean_path,
                    "lake", "env", "lean", "-j1", "-M7000",
                    "-DElab.async=false", "-R", "src",
                    "-o", "lib/" + p + ".olean",
                    "src/" + p + ".lean",
                ],
                cwd=out,
                stdout=fh,
                stderr=subprocess.STDOUT,
            )
        text = log.read_text(errors="replace")
        if res.returncode or re.search(
            r"sorryAx|uses 'sorry'|: error:|Lean\.ofReduceBool|Lean\.trustCompiler", text
        ):
            print("FAIL", mod, res.returncode, text[:2000], flush=True)
            return False
        return True

    t0 = time.monotonic()
    pending = set(order)
    done: set[str] = set()
    running: dict[object, str] = {}
    failed: set[str] = set()

    with ThreadPoolExecutor(args.workers) as pool:
        while pending or running:
            ready = sorted(m for m in pending if deps[m] <= done)
            for m in ready[: args.workers - len(running)]:
                pending.remove(m)
                running[pool.submit(compile_one, m)] = m
            if not running:
                break
            completed, _ = wait(running, timeout=600, return_when=FIRST_COMPLETED)
            if not completed:
                sys.exit("Review required after ten minutes without a completed file")
            for fut in completed:
                m = running.pop(fut)
                if fut.result():
                    done.add(m)
                    print(f"{len(done)}/{len(order)} {time.monotonic() - t0:.2f}s {m}", flush=True)
                else:
                    failed.add(m)

    if failed or len(done) != len(order):
        print(f"FAILED: {sorted(failed)}", file=sys.stderr)
        return 1

    # Axioms audit: compile AuditPoolSwap.lean in an empty audit directory
    audit_src = HERE / "AuditPoolSwap.lean"
    audit_log = out_logs / "AuditPoolSwap.log"
    audit_time = out_logs / "AuditPoolSwap.time"
    with audit_log.open("wb") as fh:
        res = subprocess.run(
            scope + [
                "/usr/bin/time", "-o", str(audit_time),
                "-f", "AuditPoolSwap\t%x\t%e\t%M\t%W\t" + sha_file(audit_src),
                "env", "LEAN_PATH=" + lean_path,
                "lake", "env", "lean", "-j1", "-M7000",
                "-DElab.async=false", str(audit_src),
            ],
            cwd=out,
            stdout=fh,
            stderr=subprocess.STDOUT,
        )
    if res.returncode != 0:
        print("FAIL AuditPoolSwap", audit_log.read_text(errors="replace")[:2000], file=sys.stderr)
        return 1

    # Verify every printed axiom lies strictly within the 86-name PIN-6/8/9 baseline
    baseline_tsv = V2_DIR / "auditfix/axioms-pin6.tsv"
    baseline = {
        line.split("\t")[0].strip()
        for line in baseline_tsv.read_text().splitlines()[1:]
        if line.strip()
    }
    text = audit_log.read_text(errors="replace")
    bad_axioms: set[str] = set()
    for m in re.finditer(r"depends on axioms: \[([^\]]*)\]", text):
        for ax in [x.strip() for x in m.group(1).split(",") if x.strip()]:
            if ax not in baseline:
                bad_axioms.add(ax)
    if bad_axioms:
        print(f"FAIL: unexpected axioms outside 86-name baseline: {sorted(bad_axioms)}", file=sys.stderr)
        return 1

    print(f"ALL {len(order)} MODULES + AuditPoolSwap PASSED (0 axioms outside 86-name baseline)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
