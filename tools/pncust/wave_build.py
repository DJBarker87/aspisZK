#!/usr/bin/env python3
"""Wave build driver for gm-pncust over lane_run.py (rev 7).

Compiles modules in dependency order, max 3 parallel jobs, waiting if MemAvailable < 16 GiB.
Stops on failed out-of-scope modules (marks dependents blocked-by the root cause) and also marks
dependents of failed in-scope modules blocked so all independent branches can be explored in one pass.
Supports --lane fund-v3|completeness|all and --only-modules / --reset-modules for iterative repair.
"""
import argparse
import concurrent.futures
import json
import pathlib
import subprocess
import sys
import threading
import time

IN_SCOPE_RULES = {"fund-v3", "completeness"}


def avail_gib() -> float:
    for line in open("/proc/meminfo"):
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
    ap.add_argument("--lane", choices=["fund-v3", "completeness", "all"], default="all")
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--min-mem-gib", type=float, default=16.0)
    ap.add_argument("--max-waves", type=int, default=0)
    ap.add_argument("--reset-failed", action="store_true", help="Retry previously failed/blocked modules")
    ap.add_argument("--reset-in-scope-failed", action="store_true", help="Retry failed in-scope modules and clear blocked")
    ap.add_argument("--sealed-root", action="append", default=[], help="Read-only sealed object root(s) already on paths_file")
    ap.add_argument("--in-scope-only", action="store_true", help="Only compile in-scope (fund-v3/completeness) modules; treat other uncompiled modules as blocked-external")
    ap.add_argument("--only", nargs="*", default=[], help="Compile only these modules (and their unmet deps)")
    args = ap.parse_args()

    cl = json.load(open(args.closure_json))
    work = pathlib.Path(args.work_dir).resolve()
    src = pathlib.Path(args.src_dir).resolve()
    obj = pathlib.Path(args.objects_dir).resolve()
    (work / "manifests").mkdir(parents=True, exist_ok=True)
    (work / "failures").mkdir(parents=True, exist_ok=True)
    res_file = work / "RESULTS.tsv"

    # Load previous status
    status = {}
    if res_file.is_file():
        for line in res_file.read_text().splitlines():
            if not line or line.startswith("#"):
                continue
            f = line.split("\t")
            if len(f) >= 2 and f[1] in ("ok", "fail", "blocked"):
                status[f[0]] = (f[1], f[2] if len(f) > 2 else "")

    # Verify ok modules actually have .olean on disk
    for m in list(status.keys()):
        if status[m][0] == "ok":
            ol = obj / (m.replace(".", "/") + ".olean")
            if not ol.is_file():
                del status[m]

    if args.reset_failed:
        status = {m: v for m, v in status.items() if v[0] == "ok"}
    elif args.reset_in_scope_failed:
        new_st = {}
        for m, v in status.items():
            if v[0] == "ok":
                new_st[m] = v
            elif v[0] == "fail" and cl["rules"].get(m) not in IN_SCOPE_RULES:
                new_st[m] = v
        status = new_st

    if args.lane == "fund-v3":
        target_set = set(cl["in_fund_v3_closure"])
    elif args.lane == "completeness":
        target_set = set(cl["in_completeness_closure"])
    else:
        target_set = set(cl["order"])

    if args.only:
        need = set()
        st_q = list(args.only)
        while st_q:
            x = st_q.pop()
            if x in need or x not in cl["imports"]:
                continue
            need.add(x)
            st_q.extend(cl["imports"][x])
        target_set = need
        for x in args.only:
            status.pop(x, None)

    sealed_mods = set()
    for sr in args.sealed_root:
        sdir = pathlib.Path(sr).resolve()
        if sdir.is_dir():
            for p in sdir.rglob("*.olean"):
                sealed_mods.add(str(p.relative_to(sdir))[:-6].replace("/", "."))

    done = set(cl["emissions"]) | set(cl["unchanged"]) | sealed_mods
    done |= {m for m, v in status.items() if v[0] == "ok"}

    if args.in_scope_only:
        for m in list(target_set):
            if m not in done and cl["rules"].get(m) not in IN_SCOPE_RULES:
                status[m] = ("blocked", f"out-of-scope:{m}[{cl['rules'].get(m, '?')}]")

    rem = [m for m in cl["order"] if m in target_set and m not in status and m not in sealed_mods]

    print(f"=== lane={args.lane} rem={len(rem)} sealed={len(sealed_mods & target_set)} already_ok={sum(1 for m in target_set if status.get(m, ('',))[0]=='ok')}", flush=True)
    lock = threading.Lock()

    def run_one(m):
        extra = cl.get("extra", {}).get(m, [])
        man = {
            "job": f"pncust-{m}",
            "format": "pin3",
            "source_revision": args.revision,
            "source_root": str(src),
            "search": ["."],
            "roots": [m],
            "paths_file": str(pathlib.Path(args.paths_file).resolve()),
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
        if extra:
            man["extra_args"] = {m: extra}
        mp = work / "manifests" / f"{m}.json"
        mp.write_text(json.dumps(man, indent=1))
        t0 = time.time()
        for attempt in range(4):
            p = subprocess.run(
                [sys.executable, args.lane_run, "run", str(mp), "--base-dir", str(src)],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
            )
            if p.returncode != 0 and "no declared format" in p.stderr and attempt < 3:
                time.sleep(2 + attempt)
                continue
            break
        last = [l for l in p.stdout.splitlines() if l.startswith("DONE")]
        det = last[-1] if last else (p.stderr.strip().splitlines() or ["?"])[-1]
        ok = p.returncode == 0
        if not ok:
            outs = sorted((work / "receipts").glob(f"{m}_*/output"), key=lambda q: q.stat().st_mtime)
            txt = outs[-1].read_text(errors="replace").splitlines()[:60] if outs else []
            (work / "failures" / f"{m}.txt").write_text("\n".join(txt) + "\n" + p.stderr[-2000:])
        return m, ok, p.returncode, det, time.time() - t0

    waves = 0
    while rem:
        if args.max_waves and waves >= args.max_waves:
            print(f"STOP_MAX_WAVES ({waves}), remaining={len(rem)}", flush=True)
            break
        ready = []
        changed_blocked = False
        for m in list(rem):
            bad = [d for d in cl["imports"][m] if status.get(d, ("ok",))[0] in ("fail", "blocked")]
            if bad:
                st = status[bad[0]]
                cause = st[1] if st[0] == "blocked" else bad[0]
                status[m] = ("blocked", cause)
                with res_file.open("a") as f:
                    f.write(f"{m}\tblocked\t{cause}\n")
                rem.remove(m)
                changed_blocked = True
            elif all(d in done for d in cl["imports"][m]):
                ready.append(m)
        if not ready:
            if changed_blocked:
                continue
            if rem:
                print(f"STUCK remaining={len(rem)} sample={rem[:5]}", flush=True)
            break

        while avail_gib() < args.min_mem_gib:
            print(f"waiting: avail={avail_gib():.1f}GiB < {args.min_mem_gib}GiB", flush=True)
            time.sleep(20)

        waves += 1
        jobs = min(args.jobs, len(ready))
        # Cap batch size per wave to 60 so we check memory and report progress cleanly
        batch = ready[:60]
        print(f"wave {waves}: {len(batch)}/{len(ready)} ready, jobs={jobs}, avail={avail_gib():.0f}GiB, rem={len(rem)}", flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            for m, ok, rc, det, dt in ex.map(run_one, batch):
                st_str = "ok" if ok else "fail"
                status[m] = (st_str, det)
                rule = cl["rules"].get(m, "?")
                with lock:
                    with res_file.open("a") as f:
                        f.write(f"{m}\t{st_str}\t{rc}\t{rule}\t{det}\t{dt:.1f}\n")
                print(f"  {m} [{rule}] {st_str} ({dt:.1f}s) {det}", flush=True)
                if ok:
                    done.add(m)
                rem.remove(m)

    # Summary
    ok_n = sum(1 for m in target_set if status.get(m, ("",))[0] == "ok")
    fail_n = sum(1 for m in target_set if status.get(m, ("",))[0] == "fail")
    blk_n = sum(1 for m in target_set if status.get(m, ("",))[0] == "blocked")
    print(f"DRIVER_DONE lane={args.lane} ok={ok_n} fail={fail_n} blocked={blk_n} rem={len(rem)}", flush=True)


if __name__ == "__main__":
    main()
