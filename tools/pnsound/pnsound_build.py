#!/usr/bin/env python3
"""Wave driver for pn-sound-20261208 over lane_run.py (rev 7).

Adapted from tools/cpport/cpquick_build.py.
- At most 3 concurrent compiles (--jobs 3 default).
- Waits until MemAvailable >= 16 GiB before launching each wave.
- Uses lane_run.py (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, -M7000, disk_floor=66).
- Supports --max-layer, --modules, --retry-failed (only after source edits!).
"""
import argparse
import concurrent.futures
import json
import pathlib
import subprocess
import sys
import time


def avail_gib() -> float:
    with open("/proc/meminfo", encoding="utf-8") as f:
        for line in f:
            if line.startswith("MemAvailable"):
                return int(line.split()[1]) / 1048576.0
    return 0.0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--closure-json", required=True)
    ap.add_argument("--src-dir", required=True)
    ap.add_argument("--lane-run", required=True)
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--work-dir", required=True)
    ap.add_argument("--objects-dir", required=True)
    ap.add_argument("--revision", required=True)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--min-mem-gib", type=float, default=16.0)
    ap.add_argument("--max-layer", type=int, default=-1)
    ap.add_argument("--modules", nargs="*", default=None)
    ap.add_argument("--stop-on-fail", action="store_true")
    a = ap.parse_args()

    if a.jobs > 3:
        sys.exit("ERROR: --jobs must be <= 3")

    cl = json.load(open(a.closure_json, encoding="utf-8"))
    work = pathlib.Path(a.work_dir)
    src = pathlib.Path(a.src_dir)
    obj = pathlib.Path(a.objects_dir)
    (work / "manifests").mkdir(parents=True, exist_ok=True)
    (work / "failures").mkdir(exist_ok=True)
    res_path = work / "RESULTS.tsv"

    order = cl["order"]
    layers = cl["layers"]
    imports = cl["imports"]

    if a.modules:
        target_set = set(a.modules)
        mods = [m for m in order if m in target_set]
    elif a.max_layer >= 0:
        mods = [m for m in order if layers[m] <= a.max_layer]
    else:
        mods = list(order)

    # Determine already-compiled modules by checking .olean existence AND lane_run SKIP?
    # Better: check if .olean exists AND we aren't explicitly asked to run it via --modules.
    # Actually lane_run.py itself checks closure_sha256 and prints SKIP if up-to-date!
    # To avoid spawning lane_run for hundreds of already-green modules whose sources haven't changed,
    # we can track done = modules with .olean present unless --modules is specified (or --recheck).
    done = set()
    target_set = set(a.modules) if a.modules else set()
    for m in order:
        if m in target_set:
            continue
        orel = obj / pathlib.Path(*m.split(".")).with_suffix(".olean")
        if orel.is_file():
            done.add(m)

    rem = [m for m in mods if m not in done]
    failed = {}
    blocked = {}

    print(f"=== pn-sound driver: {len(rem)} to build ({len(done)} already present), jobs={a.jobs}", flush=True)

    def run_one(m):
        man = {
            "job": f"pnsound-{m}",
            "format": "pin3",
            "source_revision": a.revision,
            "source_root": str(src),
            "search": ["."],
            "roots": [m],
            "paths_file": str(pathlib.Path(a.paths_file).resolve()),
            "admission": "streamb-slots/turn.sh",
            "toolchain": "leanprover/lean4:v4.36.0-rc2",
            "memory_high": "6G",
            "memory_max": "8G",
            "memory_swap_max": "0",
            "lean_mem_mb": 7000,
            "time_limit_s": 600,
            "disk_floor_gib": 66,
            "work_dir": str(work),
            "objects_dir": str(obj),
            "receipts": [],
        }
        mp = work / "manifests" / f"{m}.json"
        mp.write_text(json.dumps(man, indent=1), encoding="utf-8")
        t0 = time.time()
        for attempt in range(4):
            p = subprocess.run(
                [sys.executable, a.lane_run, "run", str(mp), "--base-dir", str(src)],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
            )
            if p.returncode != 0 and "no declared format" in p.stderr and attempt < 3:
                time.sleep(2 + attempt)
                continue
            break
        lines = [l for l in p.stdout.splitlines() if l.startswith(("DONE", "SKIP"))]
        det = lines[-1] if lines else (p.stderr.strip().splitlines() or ["?"])[-1]
        ok = p.returncode == 0
        if not ok:
            outs = sorted((work / "receipts").glob(f"{m}_*/output"), key=lambda q: q.stat().st_mtime)
            txt = outs[-1].read_text(errors="replace").splitlines()[:80] if outs else []
            (work / "failures" / f"{m}.txt").write_text("\n".join(txt) + "\n" + p.stderr[-2000:], encoding="utf-8")
        return m, ok, p.returncode, det, time.time() - t0

    while rem:
        ready = []
        for m in list(rem):
            bad = [d for d in imports[m] if d in failed or d in blocked]
            if bad:
                root_cause = blocked.get(bad[0], bad[0])
                blocked[m] = root_cause
                with res_path.open("a", encoding="utf-8") as f:
                    f.write(f"{m}\tblocked\t{root_cause}\n")
                rem.remove(m)
            elif all(d in done for d in imports[m]):
                ready.append(m)
        if not ready:
            if rem:
                print(f"STUCK ({len(rem)} remaining): {rem[:10]}", flush=True)
            break

        # Sort ready by layer then name
        ready.sort(key=lambda m: (layers[m], m))
        # Take a wave of at most 30 or all ready at lowest layer? Let's run in batches of up to 3*4=12 so we re-check memory frequently.
        batch = ready[: max(a.jobs * 4, 12)]
        while avail_gib() < a.min_mem_gib:
            print(f"waiting: avail {avail_gib():.1f} GiB < {a.min_mem_gib} GiB", flush=True)
            time.sleep(30)

        min_l = min(layers[m] for m in batch)
        max_l = max(layers[m] for m in batch)
        print(f"wave: {len(batch)}/{len(ready)} ready (layers {min_l}..{max_l}), jobs={a.jobs}, avail={avail_gib():.1f}GiB", flush=True)
        wave_failed = False
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:
            for m, ok, rc, det, dt in ex.map(run_one, batch):
                with res_path.open("a", encoding="utf-8") as f:
                    f.write(f"{m}\t{'ok' if ok else 'fail'}\t{rc}\t{det}\t{dt:.1f}\n")
                print(f"  L{layers[m]} {m}: {'ok' if ok else f'FAIL({rc})'} {det}", flush=True)
                if ok:
                    done.add(m)
                else:
                    failed[m] = det
                    wave_failed = True
                rem.remove(m)
        if wave_failed and a.stop_on_fail:
            print("STOP_ON_FAIL triggered", flush=True)
            break

    print(f"DRIVER_DONE ok={len(done)} failed={len(failed)} blocked={len(blocked)}", flush=True)
    if failed:
        print("FAILED_MODULES:", " ".join(sorted(failed.keys())), flush=True)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
