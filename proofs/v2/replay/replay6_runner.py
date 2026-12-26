#!/usr/bin/env python3
"""Capped-scope, fault-isolating Lean DAG replay runner for REPLAY6.

Runs on BUILD_HOST inside /home/.../replay6-20261222/:
  - Every Lean invocation runs in its own scope:
      systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0
      /usr/bin/time -q -o <time> -f '%x\t%e\t%M\t%W'
      env LEAN_PATH=<lp> <lean> -j1 -M7000 -DElab.async=false <flags> -R <src> -o <olean> <file>
  - At most 3 concurrent workers (-j 3, aggregate MemoryMax <= 24 GiB).
  - Isolates failures: marks only transitive dependents blocked and continues.
  - Phase 1: main closure excluding Part14_* (and Join14_*/Interior14/Withdrawal14/Tail14).
  - Phase 2: isolated coupling overlay lanes (coupling, coupling3, coupling5), each with its
             own fresh lib/ and main/lib read-only on LEAN_PATH.
  - Phase 3 (optional --with-part14): compiles all 88 Part14_* counter chunks plus
             Join14_*, Interior14, Withdrawal14, Tail14.
"""

from __future__ import annotations

import argparse
import concurrent.futures as cf
import csv
import hashlib
import os
import pathlib
import re
import subprocess
import sys
import threading
import time
from collections import defaultdict

EXTERNAL_ROOTS = {
    "Init", "Std", "Lean", "Lake", "Mathlib", "Aeneas",
    "Batteries", "Aesop", "Qq", "Plausible", "LeanSearchClient",
    "ImportGraph", "ProofWidgets", "Cli",
}
BAD_LOG_RE = re.compile(r"sorryAx|uses 'sorry'|: error:|ofReduceBool|trustCompiler")


def strip_lean_comments(text: str) -> str:
    out = []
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


def sha256_file(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build_lean_path(lib_dirs: list[pathlib.Path], aeneas_lean: pathlib.Path) -> str:
    parts = [str(d) for d in lib_dirs] + [str(aeneas_lean / ".lake/build/lib/lean")]
    for pkg in sorted((aeneas_lean / ".lake/packages").iterdir()):
        p = pkg / ".lake/build/lib/lean"
        if p.is_dir():
            parts.append(str(p))
    return ":".join(parts)


def run_dag(
    name: str,
    rows: list[dict[str, str]],
    work: pathlib.Path,
    lean_bin: pathlib.Path,
    lean_path: str,
    jobs: int,
    mem_high: str,
    mem_max: str,
    skip_done: bool = True,
) -> dict[str, int]:
    src_dir = work / "src"
    lib_dir = work / "lib"
    log_dir = work / "logs"
    lib_dir.mkdir(parents=True, exist_ok=True)
    log_dir.mkdir(parents=True, exist_ok=True)

    runs_path = work / "runs.tsv"
    already_ok: dict[str, str] = {}
    if skip_done and runs_path.is_file():
        for r in csv.DictReader(runs_path.open(), delimiter="\t"):
            if r["exit"] == "0" and r["swaps"] == "0":
                rel = r["module"].replace(".", "/")
                if (lib_dir / f"{rel}.olean").is_file():
                    already_ok[r["module"]] = r["source_sha256"]

    by_mod = {r["module"]: r for r in rows}
    target_mods = set(by_mod.keys())

    # Build dependency graph restricted to target_mods (already_ok modules count as satisfied).
    indeg: dict[str, int] = {}
    rev: dict[str, list[str]] = defaultdict(list)
    to_run: set[str] = set()
    for r in rows:
        m = r["module"]
        if m in already_ok and already_ok[m] == r["sha256"]:
            continue
        to_run.add(m)

    for m in to_run:
        p = src_dir / (m.replace(".", "/") + ".lean")
        ds = {d for d in parse_imports(p.read_text()) if d in to_run}
        indeg[m] = len(ds)
        for d in ds:
            rev[d].append(m)

    ready = [r["module"] for r in rows if r["module"] in to_run and indeg[r["module"]] == 0]
    if not runs_path.is_file() or not skip_done:
        runs_fh = runs_path.open("w", newline="")
        runs_fh.write("order\tmodule\texit\twall_s\tpeak_rss_KiB\tswaps\tsource_sha256\tstatus\n")
        runs_fh.flush()
    else:
        runs_fh = runs_path.open("a", newline="")

    total = len(to_run)
    done = 0
    failed = 0
    blocked_mods: set[str] = set()
    max_rss = 0
    total_swaps = 0
    sum_wall = 0.0
    t0 = time.monotonic()

    print(f"[{name}] Starting: {total} modules to compile ({len(already_ok)} already OK), jobs={jobs}", flush=True)

    def compile_one(mod: str):
        r = by_mod[mod]
        rel = mod.replace(".", "/")
        olean = lib_dir / f"{rel}.olean"
        olean.parent.mkdir(parents=True, exist_ok=True)
        src = src_dir / f"{rel}.lean"
        log_file = log_dir / f"{mod}.log"
        time_file = log_dir / f"{mod}.time"
        flags = r.get("flags", "").split() if r.get("flags") else []
        cmd = [
            "systemd-run", "--user", "--scope", "-q",
            "-p", f"MemoryHigh={mem_high}",
            "-p", f"MemoryMax={mem_max}",
            "-p", "MemorySwapMax=0",
            "/usr/bin/time", "-q", "-o", str(time_file), "-f", "%x\t%e\t%M\t%W",
            "env", f"LEAN_PATH={lean_path}", str(lean_bin),
            "-j1", "-M7000", "-DElab.async=false",
            *flags, "-R", str(src_dir),
            "-o", str(olean), str(src),
        ]
        with log_file.open("w") as lf:
            res = subprocess.run(cmd, stdout=lf, stderr=subprocess.STDOUT)
        ec, wall, rss, swaps = res.returncode, 0.0, 0, 0
        if time_file.is_file():
            lines = time_file.read_text().strip().splitlines()
            if lines:
                parts = lines[-1].split("\t")
                if len(parts) == 4:
                    ec, wall, rss, swaps = int(parts[0]), float(parts[1]), int(parts[2]), int(parts[3])
        bad_log = False
        if res.returncode == 0 and log_file.is_file():
            txt = log_file.read_text(errors="replace")
            if BAD_LOG_RE.search(txt):
                bad_log = True
        status = "OK"
        if res.returncode != 0:
            status = f"FAIL_EXIT_{res.returncode}"
        elif swaps != 0:
            status = f"FAIL_SWAPS_{swaps}"
        elif bad_log:
            status = "FAIL_LOG"
        return r["order"], mod, res.returncode, wall, rss, swaps, r["sha256"], status

    def mark_blocked(bad_mod: str) -> None:
        stack = list(rev[bad_mod])
        while stack:
            nxt = stack.pop()
            if nxt in blocked_mods:
                continue
            blocked_mods.add(nxt)
            if nxt in ready:
                ready.remove(nxt)
            stack.extend(rev[nxt])

    inflight: dict[cf.Future, str] = {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or inflight:
            while ready and len(inflight) < jobs:
                m = ready.pop(0)
                if m in blocked_mods:
                    continue
                inflight[pool.submit(compile_one, m)] = m
            if not inflight:
                break
            done_futs, _ = cf.wait(inflight.keys(), return_when=cf.FIRST_COMPLETED)
            for fut in done_futs:
                inflight.pop(fut)
                ord_s, mod, rc, wall, rss, swaps, sha, status = fut.result()
                sum_wall += wall
                if rss > max_rss:
                    max_rss = rss
                total_swaps += swaps
                runs_fh.write(f"{ord_s}\t{mod}\t{rc}\t{wall:.2f}\t{rss}\t{swaps}\t{sha}\t{status}\n")
                runs_fh.flush()
                if status != "OK":
                    failed += 1
                    print(f"[{name}] FAIL {mod} ({status}) wall={wall:.2f}s rss={rss}KiB", file=sys.stderr, flush=True)
                    mark_blocked(mod)
                else:
                    done += 1
                    if done % 50 == 0 or done == total or wall >= 40.0:
                        el = time.monotonic() - t0
                        print(f"[{name}] [{done}/{total}] {mod} OK wall={wall:.2f}s rss={rss}KiB elapsed={el:.0f}s fail={failed} blk={len(blocked_mods)}", flush=True)
                    for nxt in rev[mod]:
                        if nxt in blocked_mods:
                            continue
                        indeg[nxt] -= 1
                        if indeg[nxt] == 0:
                            ready.append(nxt)

    # Record blocked modules explicitly.
    for m in sorted(blocked_mods):
        r = by_mod[m]
        runs_fh.write(f"{r['order']}\t{m}\t-1\t0.00\t0\t0\t{r['sha256']}\tBLOCKED\n")
    runs_fh.flush()
    runs_fh.close()
    el = time.monotonic() - t0
    print(f"[{name}] DONE ok={done}/{total} fail={failed} blocked={len(blocked_mods)} sum_wall={sum_wall:.2f}s elapsed={el:.1f}s max_rss_KiB={max_rss} swaps={total_swaps}", flush=True)
    return {"total": total, "done": done, "failed": failed, "blocked": len(blocked_mods), "max_rss": max_rss, "swaps": total_swaps}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("root", type=pathlib.Path)
    ap.add_argument("--phase", choices=("all", "main-fast", "lanes", "part14"), default="all")
    ap.add_argument("-j", "--jobs", type=int, default=3)
    ap.add_argument("--mem-high", default="6G")
    ap.add_argument("--mem-max", default="8G")
    args = ap.parse_args()

    if args.jobs > 3:
        raise SystemExit("Refusing more than 3 concurrent workers")

    root = args.root.resolve()
    lean_bin = pathlib.Path(os.environ["LEAN_BIN_DIR"]) / "lean"
    aeneas_lean = pathlib.Path(os.environ["AENEAS_LEAN"])

    sel_rows = [
        r for r in csv.DictReader((root / "SELECTION-V2.tsv").open(), delimiter="\t")
        if r["rule"] not in ("toolchain", "library", "fixture")
    ]
    part14_set = {
        r["module"] for r in sel_rows
        if r["module"].startswith(("Part14_", "Join14_")) or r["module"] in ("Interior14", "Withdrawal14", "Tail14")
    }
    fast_rows = [r for r in sel_rows if r["module"] not in part14_set]
    p14_rows = [r for r in sel_rows if r["module"] in part14_set]

    if args.phase in ("all", "main-fast"):
        lp_main = build_lean_path([root / "main/lib"], aeneas_lean)
        run_dag("main-fast", fast_rows, root / "main", lean_bin, lp_main, args.jobs, args.mem_high, args.mem_max)

    if args.phase in ("all", "lanes"):
        coup_rows = list(csv.DictReader((root / "SELECTION-COUPLING.tsv").open(), delimiter="\t"))
        for lane in ("coupling", "coupling3", "coupling5"):
            lrows = [r for r in coup_rows if r["lane"] == lane]
            lp_lane = build_lean_path([root / f"main-{lane}/lib", root / "main/lib"], aeneas_lean)
            run_dag(f"lane-{lane}", lrows, root / f"main-{lane}", lean_bin, lp_lane, args.jobs, args.mem_high, args.mem_max)

    if args.phase in ("all", "part14"):
        lp_main = build_lean_path([root / "main/lib"], aeneas_lean)
        run_dag("part14", p14_rows, root / "main", lean_bin, lp_main, args.jobs, args.mem_high, args.mem_max)

    (root / f"done-{args.phase}").write_text(f"finished {time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
