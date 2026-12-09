#!/usr/bin/env python3
"""Wave driver for pn-privacy over lane_run.py (rev 7).

Runs in dependency order, at most 4 compiles at a time, only launching when
MemAvailable >= 16 GiB. Never reruns a failed module unless its source sha256
changed since the failure. Stops on out-of-scope failures (does not edit them).
"""
import argparse
import concurrent.futures
import hashlib
import json
import pathlib
import subprocess
import sys
import threading
import time

EXTRA = {
    "AspisFormal.CircleFibreRoots": ["-DmaxRecDepth=20000"],
    "R0P.CircleSampler": ["-DmaxHeartbeats=1000000"],
}


def avail_gib() -> float:
    with open("/proc/meminfo", "r", encoding="utf-8") as f:
        for line in f:
            if line.startswith("MemAvailable"):
                return int(line.split()[1]) / 1048576.0
    return 0.0


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--plan", required=True)
    ap.add_argument("--src-dir", required=True)
    ap.add_argument("--lane-run", required=True)
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--work-dir", required=True)
    ap.add_argument("--objects-dir", required=True)
    ap.add_argument("--revision", required=True)
    ap.add_argument("--subset", choices=["hl", "priv", "comp", "all"], default="hl")
    ap.add_argument("--max-jobs", type=int, default=4)
    ap.add_argument("--min-mem-gib", type=float, default=16.0)
    ap.add_argument("--max-layer", type=int, default=0, help="0 = no limit")
    ap.add_argument("--only-modules", default="", help="comma-separated module list")
    ap.add_argument("--joint-imports", default="", help="json file listing modules hard-linked from sealed joint root")
    args = ap.parse_args()

    plan = json.loads(pathlib.Path(args.plan).read_text(encoding="utf-8"))
    src_dir = pathlib.Path(args.src_dir).resolve()
    work_dir = pathlib.Path(args.work_dir).resolve()
    obj_dir = pathlib.Path(args.objects_dir).resolve()
    paths_file = pathlib.Path(args.paths_file).resolve()

    (work_dir / "manifests").mkdir(parents=True, exist_ok=True)
    (work_dir / "failures").mkdir(parents=True, exist_ok=True)
    res_file = work_dir / "RESULTS.tsv"

    # Load previous results keyed by module -> (status, src_sha, detail)
    prev = {}
    if res_file.is_file():
        for line in res_file.read_text(encoding="utf-8").splitlines():
            if not line or line.startswith("#"):
                continue
            parts = line.split("\t")
            if len(parts) >= 3:
                prev[parts[0]] = (parts[1], parts[2], parts[3] if len(parts) > 3 else "")

    mods_meta = plan["modules"]
    unchanged_set = set(plan["unchanged"])
    base_set = set(plan["base"])

    if args.only_modules:
        target_set = set(m.strip() for m in args.only_modules.split(",") if m.strip())
        # include transitive deps in plan["modules"]
        st = list(target_set)
        while st:
            x = st.pop()
            if x in mods_meta:
                for d in mods_meta[x]["deps"]:
                    if d in mods_meta and d not in target_set:
                        target_set.add(d)
                        st.append(d)
        order = [m for m in plan["order"] if m in target_set]
    else:
        if args.subset == "hl":
            order = [m for m in plan["order"] if mods_meta[m]["in_hl"]]
        elif args.subset == "priv":
            order = [m for m in plan["order"] if mods_meta[m]["in_priv"]]
        elif args.subset == "comp":
            order = [m for m in plan["order"] if mods_meta[m]["in_comp"]]
        else:
            order = list(plan["order"])

    if args.max_layer > 0:
        order = [m for m in order if mods_meta[m]["layer"] <= args.max_layer]

    joint_set = set()
    if args.joint_imports:
        ji = json.loads(pathlib.Path(args.joint_imports).read_text(encoding="utf-8"))
        joint_set = set(ji.get("modules", []))

    # Compute current src sha for every module in order (skipping prebuilt joint imports)
    cur_sha = {}
    for m in order:
        if m in joint_set and (obj_dir / (m.replace(".", "/") + ".olean")).is_file():
            cur_sha[m] = "joint_import"
            continue
        sp = src_dir / (m.replace(".", "/") + ".lean")
        if not sp.is_file():
            sys.exit(f"ERROR: missing staged source {sp}")
        cur_sha[m] = sha256_file(sp)

    # Determine already-done (ok with matching src_sha AND olean exists AND all deps done)
    # and already-failed (fail with matching src_sha -> never rerun unchanged!)
    status = {}
    done = set(unchanged_set) | set(base_set)

    for m in order:
        p = prev.get(m)
        olean = obj_dir / (m.replace(".", "/") + ".olean")
        if m in joint_set and olean.is_file():
            status[m] = ("ok", "joint_import")
            done.add(m)
            continue
        deps_in_plan = [d for d in mods_meta[m]["deps"] if d in mods_meta]
        if p and p[0] == "ok" and p[1] == cur_sha[m] and olean.is_file() and all(d in done for d in deps_in_plan):
            status[m] = ("ok", p[2])
            done.add(m)
        elif p and p[0] in ("fail", "oom", "out_of_scope_fail") and p[1] == cur_sha[m]:
            if all(d in done for d in deps_in_plan):
                status[m] = (p[0], p[2])

    rem = [m for m in order if m not in status]
    print(f"=== subset={args.subset} total={len(order)} already_ok={len([m for m in order if status.get(m, ('',))[0]=='ok'])} already_fail={len([m for m in order if status.get(m, ('',))[0] in ('fail','oom','out_of_scope_fail')])} remaining={len(rem)}", flush=True)

    lock = threading.Lock()

    def run_one(m):
        meta = mods_meta[m]
        man = {
            "job": f"pnpriv-{m}",
            "format": "pin3",
            "source_revision": args.revision,
            "source_root": str(src_dir),
            "search": ["."],
            "roots": [m],
            "paths_file": str(paths_file),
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
        if m in EXTRA:
            man["extra_args"] = EXTRA[m]
        mp = work_dir / "manifests" / f"{m}.json"
        mp.write_text(json.dumps(man, indent=1), encoding="utf-8")

        t0 = time.time()
        p = None
        for attempt in range(4):
            p = subprocess.run(
                [sys.executable, args.lane_run, "run", str(mp), "--base-dir", str(src_dir)],
                stdin=subprocess.DEVNULL,
                capture_output=True,
                text=True,
            )
            if p.returncode != 0 and "no declared format" in p.stderr and attempt < 3:
                time.sleep(2 + attempt)
                continue
            break
        dt = time.time() - t0
        last = [l for l in p.stdout.splitlines() if l.startswith("DONE")]
        det = last[-1] if last else (p.stderr.strip().splitlines() or ["?"])[-1]
        ok = p.returncode == 0
        if ok:
            st = "ok"
        else:
            outs = sorted((work_dir / "receipts").glob(f"{m}_*/output"), key=lambda q: q.stat().st_mtime)
            txt = outs[-1].read_text(errors="replace").splitlines()[:60] if outs else []
            (work_dir / "failures" / f"{m}.txt").write_text(
                "\n".join(txt) + "\n--- STDERR ---\n" + p.stderr[-2000:], encoding="utf-8"
            )
            if p.returncode in (134, 137, -9, -6) or "exit=134" in det or "exit=137" in det or "OOM" in p.stderr:
                st = "oom"
            elif not meta["in_scope"]:
                st = "out_of_scope_fail"
            else:
                st = "fail"
        return m, st, p.returncode, det, dt

    while rem:
        ready = []
        progressed = False
        for m in list(rem):
            bad = [d for d in mods_meta[m]["deps"] if d in status and status[d][0] != "ok"]
            if bad:
                d0 = bad[0]
                root_cause = status[d0][1] if status[d0][0] == "blocked" else d0
                status[m] = ("blocked", root_cause)
                rem.remove(m)
                progressed = True
            elif all(d in done for d in mods_meta[m]["deps"]):
                ready.append(m)

        if not ready:
            if not progressed and rem:
                print("STUCK", rem[:10], flush=True)
            break

        # Cap batch size so we check memory frequently
        batch = ready[: max(args.max_jobs * 4, 16)]
        while avail_gib() < args.min_mem_gib:
            print(f"waiting: avail={avail_gib():.1f}GiB < {args.min_mem_gib}GiB", flush=True)
            time.sleep(20)

        jobs = min(args.max_jobs, len(batch))
        print(f"wave: ready={len(ready)} batch={len(batch)} jobs={jobs} avail={avail_gib():.0f}GiB", flush=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as ex:
            for m, st, rc, det, dt in ex.map(run_one, batch):
                status[m] = (st, det)
                with lock:
                    with res_file.open("a", encoding="utf-8") as f:
                        f.write(f"{m}\t{st}\t{cur_sha[m]}\t{rc}\t{det}\t{dt:.1f}\n")
                if st == "ok":
                    done.add(m)
                else:
                    tag = " [OUT-OF-SCOPE]" if st == "out_of_scope_fail" else (" [OOM]" if st == "oom" else "")
                    print(f"FAIL{tag}: {m} ({mods_meta[m]['rule']}, layer={mods_meta[m]['layer']}) rc={rc} {det}", flush=True)
                rem.remove(m)

    counts = {}
    for m in order:
        k = status.get(m, ("unreached", ""))[0]
        counts[k] = counts.get(k, 0) + 1
    print(f"WAVE_SUMMARY subset={args.subset} counts={counts}", flush=True)


if __name__ == "__main__":
    main()
