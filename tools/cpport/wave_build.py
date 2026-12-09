#!/usr/bin/env python3
"""Wave-parallel dispatcher over lane_run.py (rev 7) for gm-cpport.

Runs ONLY through lane_run.py (6G / 8G / -M7000, MemorySwapMax=0, disk_floor_gib=66).
Never reruns a failed module unchanged (lane_run.py enforces receipt hash checking).
Max concurrency defaults to 6 (6 * 8G = 48 GiB < 80 GiB).
"""
import argparse
import concurrent.futures
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "Lake",
}

def parse_imports(path: pathlib.Path):
    out, depth = [], 0
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        t = line.strip()
        if depth or t.startswith("/-"):
            depth = max(0, depth + t.count("/-") - t.count("-/"))
            continue
        if not t or t.startswith("--") or t in ("module", "prelude"):
            continue
        m = re.match(r"(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", t)
        if not m:
            break
        if m.group(1).split(".")[0] not in EXT_PREFIXES:
            out.append(m.group(1))
    return out

def compute_waves(src_dir: pathlib.Path, targets: list[str]):
    target_set = set(targets)
    deps = {}
    for m in targets:
        p = src_dir / f"{m}.lean"
        if not p.is_file():
            raise SystemExit(f"missing source: {p}")
        deps[m] = [d for d in parse_imports(p) if d in target_set]
    waves = []
    done = set()
    rem = set(targets)
    while rem:
        ready = sorted(m for m in rem if all(d in done for d in deps[m]))
        if not ready:
            raise SystemExit(f"cycle or unsatisfied dep in {sorted(rem)}")
        waves.append(ready)
        done.update(ready)
        rem -= set(ready)
    return waves

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lane-run", required=True)
    ap.add_argument("--src-dir", required=True)
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--work-dir", required=True)
    ap.add_argument("--objects-dir", required=True)
    ap.add_argument("--source-revision", required=True)
    ap.add_argument("--jobs", type=int, default=6)
    ap.add_argument("--targets", nargs="+", required=True)
    args = ap.parse_args()

    src_dir = pathlib.Path(args.src_dir).resolve()
    work_dir = pathlib.Path(args.work_dir).resolve()
    obj_dir = pathlib.Path(args.objects_dir).resolve()
    lane_run = pathlib.Path(args.lane_run).resolve()
    runs_dir = work_dir / "runs"
    manifests_dir = work_dir / "manifests"
    receipts_dir = work_dir / "receipts"
    runs_dir.mkdir(parents=True, exist_ok=True)
    manifests_dir.mkdir(parents=True, exist_ok=True)
    receipts_dir.mkdir(parents=True, exist_ok=True)

    waves = compute_waves(src_dir, args.targets)
    print(f"Total targets: {len(args.targets)} across {len(waves)} waves (max_jobs={args.jobs})", flush=True)

    for wi, wave in enumerate(waves, 1):
        print(f"=== WAVE {wi}/{len(waves)} ({len(wave)} modules): {', '.join(wave)} ===", flush=True)

        def run_one(idx_mod):
            idx, mod = idx_mod
            if idx > 0:
                time.sleep(0.35 * idx)
            man = {
                "job": f"cpport-{mod}",
                "format": "pin3",
                "source_revision": args.source_revision,
                "source_root": str(src_dir),
                "search": ["."],
                "roots": [mod],
                "paths_file": str(pathlib.Path(args.paths_file).resolve()),
                "admission": "streamb-slots/turn.sh",
                "toolchain": "leanprover/lean4:v4.36.0-rc2",
                "memory_high": "6G",
                "memory_max": "8G",
                "memory_swap_max": "0",
                "lean_mem_mb": 7000,
                "time_limit_s": 600,
                "disk_floor_gib": 66,
                "work_dir": str(work_dir),
                "objects_dir": str(obj_dir),
                "receipts": [],
            }
            mpath = manifests_dir / f"{mod}.json"
            mpath.write_text(json.dumps(man, indent=2), encoding="utf-8")
            proc = subprocess.run(
                [sys.executable, str(lane_run), "run", str(mpath), "--base-dir", str(src_dir)],
                stdin=subprocess.DEVNULL,
                start_new_session=True,
                capture_output=True, text=True,
            )
            return mod, proc.returncode, proc.stdout.strip(), proc.stderr.strip()

        failed = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=min(args.jobs, len(wave))) as ex:
            futs = [ex.submit(run_one, (i, m)) for i, m in enumerate(wave)]
            for fut in concurrent.futures.as_completed(futs):
                mod, rc, out, err = fut.result()
                last = out.splitlines()[-1] if out else "(no stdout)"
                print(f"  [{mod}] rc={rc} | {last}", flush=True)
                if rc != 0:
                    failed.append((mod, rc, err or out))

        # Rebuild clean LEDGER.tsv after each wave
        if wave:
            subprocess.run(
                [sys.executable, str(lane_run), "ledger", str(manifests_dir / f"{wave[0]}.json"), "--base-dir", str(src_dir)],
                capture_output=True, text=True,
            )

        if failed:
            print("WAVE FAILED:", flush=True)
            for mod, rc, msg in failed:
                print(f"--- FAIL {mod} (rc={rc}) ---", flush=True)
                print(msg[:2000], flush=True)
                for outf in sorted(receipts_dir.glob(f"{mod}_*/output")):
                    lines = [l for l in outf.read_text(errors="replace").splitlines() if "error:" in l or "unknown" in l]
                    if lines:
                        print("  ERRORS:\n  " + "\n  ".join(lines[:15]), flush=True)
            return 1

    print("ALL WAVES GREEN", flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
