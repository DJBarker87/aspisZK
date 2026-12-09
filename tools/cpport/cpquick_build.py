#!/usr/bin/env python3
"""CPQUICK driver over lane_run.py (rev 7). One module at a time, sources unchanged, in dependency order.
Skips modules with a failed/blocked import (recorded as blocked-by the root cause). Never reruns a failure.
Input: closure json from cpquick_closure.py (order, imports, class). Runs only class-b modules."""
import argparse, json, pathlib, subprocess, sys, time, threading

ap = argparse.ArgumentParser()
ap.add_argument("--closure-json", required=True)
ap.add_argument("--src-dir", required=True)
ap.add_argument("--lane-run", required=True)
ap.add_argument("--paths-file", required=True)
ap.add_argument("--work-dir", required=True)
ap.add_argument("--objects-dir", required=True)
ap.add_argument("--revision", required=True)
ap.add_argument("--limit", type=int, default=0)
a = ap.parse_args()
cl = json.load(open(a.closure_json))
work, src = pathlib.Path(a.work_dir), pathlib.Path(a.src_dir)
(work / "manifests").mkdir(parents=True, exist_ok=True)
(work / "failures").mkdir(exist_ok=True)
status = {}   # module -> ("ok"|"fail"|"blocked", detail)
res = work / "RESULTS.tsv"
done_prev = {}
if res.is_file():
    for l in res.read_text().splitlines():
        f = l.split("\t")
        done_prev[f[0]] = f[1:]
for m_, v_ in done_prev.items():
    if v_ and v_[0] in ('ok','fail','blocked'): status[m_] = (v_[0], v_[1] if len(v_) > 1 else '')
import concurrent.futures
def avail_gib():
    for l in open("/proc/meminfo"):
        if l.startswith("MemAvailable"): return int(l.split()[1]) / 1048576
    return 0
def closure_of(root):
    seen, st = set(), [root]
    while st:
        x = st.pop()
        if x in seen or x not in cl["imports"]: continue
        seen.add(x); st += cl["imports"][x]
    return seen
comp = closure_of("CpAlignFinalComposed")
bset = [m for m in cl["order"] if cl["class"][m] == "b"]
phases = [("P1-composed-closure", [m for m in bset if m in comp]),
          ("P2-rest", [m for m in bset if m not in comp and m != "CpAlignFinalAdopted"]),
          ("P3-adopted", [m for m in bset if m == "CpAlignFinalAdopted"])]
wr = threading.Lock()
def run_one(m):
    man = {"job": f"cpquick-{m}", "format": "pin3", "source_revision": a.revision, "source_root": str(src),
           "search": ["."], "roots": [m], "paths_file": str(pathlib.Path(a.paths_file).resolve()),
           "admission": "streamb-slots/turn.sh", "toolchain": "leanprover/lean4:v4.36.0-rc2",
           "memory_high": "6G", "memory_max": "8G", "memory_swap_max": "0", "lean_mem_mb": 7000,
           "time_limit_s": 600, "disk_floor_gib": 66, "work_dir": str(work), "objects_dir": str(pathlib.Path(a.objects_dir)),
           "receipts": []}
    mp = work / "manifests" / f"{m}.json"
    mp.write_text(json.dumps(man, indent=1))
    t0 = time.time()
    for attempt in range(4):   # the runner's .format check races between parallel runs (0.1 s, nothing compiled): retry that only
        p = subprocess.run([sys.executable, a.lane_run, "run", str(mp), "--base-dir", str(src)],
                           stdin=subprocess.DEVNULL, capture_output=True, text=True)
        if p.returncode != 0 and "no declared format" in p.stderr and attempt < 3:
            time.sleep(2 + attempt); continue
        break
    last = [l for l in p.stdout.splitlines() if l.startswith("DONE")]
    det = last[-1] if last else (p.stderr.strip().splitlines() or ["?"])[-1]
    ok = p.returncode == 0
    if not ok:
        outs = sorted((work / "receipts").glob(f"{m}_*/output"), key=lambda q: q.stat().st_mtime)
        txt = outs[-1].read_text(errors="replace").splitlines()[:40] if outs else []
        (work / "failures" / f"{m}.txt").write_text("\n".join(txt) + "\n" + p.stderr[-2000:])
    return m, ok, p.returncode, det, time.time() - t0
for pname, mods in phases:
    done = set(m for m in cl["order"] if cl["class"][m] != "b")
    done |= set(m for m, v in status.items() if v[0] == "ok")
    rem = [m for m in mods if m not in status]
    print(f"=== {pname}: {len(rem)} modules", flush=True)
    while rem:
        ready = []
        for m in list(rem):
            bad = [d for d in cl["imports"][m] if status.get(d, ("ok",))[0] in ("fail", "blocked")]
            if bad:
                st = status[bad[0]]
                status[m] = ("blocked", st[1] if st[0] == "blocked" else bad[0])
                with res.open("a") as f: f.write(f"{m}\tblocked\t{status[m][1]}\n")
                rem.remove(m)
            elif all(d in done for d in cl["imports"][m]):
                ready.append(m)
        if not ready:
            if rem: print("STUCK", rem[:5], flush=True)
            break
        while avail_gib() < 24:
            print('waiting: avail', int(avail_gib()), 'GiB', flush=True); time.sleep(30)
        jobs = 4
        print(f"wave: {len(ready)} ready, jobs={jobs}, avail={avail_gib():.0f}GiB", flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            for m, ok, rc, det, dt in ex.map(run_one, ready):
                status[m] = ("ok" if ok else "fail", det)
                with res.open("a") as f: f.write(f"{m}\t{'ok' if ok else 'fail'}\t{rc}\t{det}\t{dt:.1f}\n")
                print(m, status[m][0], det, flush=True)
                if ok: done.add(m)
                rem.remove(m)
    with res.open("a") as f: f.write(f"#PHASE_END\t{pname}\n")
    print("PHASE_END", pname, flush=True)
print("DRIVER_DONE", flush=True)
