#!/usr/bin/env python3
"""Clean dependency-ordered Lean replay runner for the frozen pin3 selection.

Matches the resource limits and receipt structure of OFFLOADS/pin3b-build-20261202/scripts/pin3_walk.py:
  - Compiles every module in plan.json from source in ONE new empty directory.
  - Admission through ~/streamb-slots/turn.sh (STREAMB_CAP_G=8).
  - Each compile runs in its own transient systemd --user scope:
      MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, TasksMax=256, timeout 1800s.
  - Lean flags: --root=<src_dir> -j1 -M7000 -DElab.async=false (+ per-module extra if any).
  - Stops cleanly if free disk drops below DISK_FLOOR_GIB (default 80 GiB).
  - Continues past failures, marking transitive dependants blocked without retrying or raising limits.
  - Writes SUMMARY.txt, MODULES.tsv, RECEIPTS.tsv, BREAKAGE.tsv, OBJECTS.sha256, walk.json, DONE.
"""
import collections
import concurrent.futures as cf
import hashlib
import heapq
import json
import os
import pathlib
import re
import shutil
import signal
import subprocess
import sys
import threading
import time

OFFLOADS = pathlib.Path(os.environ.get("OFFLOADS", str(pathlib.Path.home() / "project-offloads")))
BUILD_DIR = pathlib.Path(os.environ.get("BUILD_DIR", str(OFFLOADS / "replay-pin3-20261202")))
BASE_DIR = OFFLOADS / "base-20261125/work2"
LEAN_BIN = BASE_DIR / "toolchain/bin/lean"
TURN_SH = pathlib.Path.home() / "streamb-slots/turn.sh"

MAX_WORKERS = int(os.environ.get("MAX_WORKERS", "1"))
assert 1 <= MAX_WORKERS <= 8, f"MAX_WORKERS must be 1..8 (got {MAX_WORKERS})"
TIMEOUT_S = int(os.environ.get("TIMEOUT_S", "1800"))
DISK_FLOOR_GIB = int(os.environ.get("DISK_FLOOR_GIB", "80"))
DISK_FLOOR_BYTES = DISK_FLOOR_GIB * (1024 ** 3)
SUMMARY_INTERVAL_S = int(os.environ.get("SUMMARY_INTERVAL_S", "300"))
UNIT_PREFIX = os.environ.get("UNIT_PREFIX", "replay-pin3")


def utc_now() -> str:
    return time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())


def atomic_write(path: pathlib.Path, content: str):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(content, encoding="utf-8")
    tmp.replace(path)


def sanitize_tsv(s: str) -> str:
    return re.sub(r"[\t\r\n]+", " ", s).strip()


def build_lean_env() -> dict:
    pk = sorted(
        p for p in (BASE_DIR / "aeneas/backends/lean/.lake/packages").glob("*/.lake/build/lib/lean")
        if p.is_dir()
    )
    paths = [BUILD_DIR / "objects", BASE_DIR / "aeneas-direct"] + pk
    env = {k: v for k, v in os.environ.items() if not k.startswith(("ELAN", "LEAN", "LAKE"))}
    env["LEAN_PATH"] = ":".join(map(str, paths))
    env["PATH"] = str(BASE_DIR / "toolchain/bin") + ":" + env.get("PATH", "/usr/bin:/bin")
    env["STREAMB_CAP_G"] = "8"
    return env


def parse_time_log(text: str):
    rss_kb = 0
    swaps = 0
    m = re.search(r"Maximum resident set size \(kbytes\):\s*(\d+)", text)
    if m:
        rss_kb = int(m.group(1))
    m2 = re.search(r"Swaps:\s*(\d+)", text)
    if m2:
        swaps = int(m2.group(1))
    return rss_kb, swaps


def extract_error_lines(stdout: str, stderr: str, rc: int) -> list:
    lines = []
    combined = (stdout + "\n" + stderr).splitlines()
    for line in combined:
        s = line.strip()
        if not s:
            continue
        if "error:" in s or re.search(r"\berror\b", s, re.I):
            lines.append(s)
            if len(lines) >= 5:
                break
    if not lines and rc != 0:
        for line in combined:
            s = line.strip()
            if s:
                lines.append(s)
                if len(lines) >= 5:
                    break
    if not lines and rc != 0:
        if rc == 124:
            lines.append(f"TIMEOUT after {TIMEOUT_S}s (exit 124)")
        elif rc == 137:
            lines.append("KILLED / OOM (exit 137)")
        else:
            lines.append(f"non-zero exit {rc} with no diagnostic output")
    return lines[:5]


def main():
    plan_path = BUILD_DIR / "plan.json"
    plan = json.loads(plan_path.read_text(encoding="utf-8"))
    assert plan.get("format") == "pin3", f"Expected format=pin3, got {plan.get('format')}"
    mods = plan["modules"]
    rebuild_set = set(mods.keys())
    src_dir = BUILD_DIR / "src"
    obj_dir = BUILD_DIR / "objects"
    receipts_dir = BUILD_DIR / "receipts"
    obj_dir.mkdir(parents=True, exist_ok=True)
    receipts_dir.mkdir(parents=True, exist_ok=True)

    env = build_lean_env()
    ver = subprocess.run([str(LEAN_BIN), "--version"], capture_output=True, text=True).stdout.strip()
    atomic_write(
        BUILD_DIR / "ENVIRONMENT.txt",
        f"lean: {ver}\nMAX_WORKERS: {MAX_WORKERS}\nTIMEOUT_S: {TIMEOUT_S}\nDISK_FLOOR_GIB: {DISK_FLOOR_GIB}\n"
        f"LIMITS: MemoryHigh=6G MemoryMax=8G MemorySwapMax=0 TasksMax=256\nLEAN_PATH:\n"
        + "\n".join("  " + p.replace(str(OFFLOADS), "OFFLOADS") for p in env["LEAN_PATH"].split(":"))
        + "\n",
    )

    deps_in = {m: list(mods[m]["deps"]) for m in rebuild_set}
    rev_in = collections.defaultdict(list)
    for m, ds in deps_in.items():
        for d in ds:
            rev_in[d].append(m)

    walk_path = BUILD_DIR / "walk.json"
    if walk_path.exists():
        st = json.loads(walk_path.read_text(encoding="utf-8"))
    else:
        st = {
            "started_utc": utc_now(),
            "status": "running",
            "counter": 0,
            "done": [],
            "failed": [],
            "blocked": {},
            "records": {},
        }

    done = set(st["done"])
    failed = set(st["failed"])
    blocked = {k: list(v) for k, v in st["blocked"].items()}
    records = dict(st["records"])
    in_flight = set()
    active_units = set()
    stop_event = threading.Event()
    stop_code = [0]
    state_lock = threading.Lock()
    turn_lock = threading.Lock()
    start_mono = time.monotonic()

    def propagate_blocked(fail_mod: str):
        q = collections.deque(rev_in.get(fail_mod, ()))
        seen = set()
        while q:
            y = q.popleft()
            if y in seen:
                continue
            seen.add(y)
            if y not in done and y not in failed:
                cur = blocked.setdefault(y, [])
                if fail_mod not in cur:
                    cur.append(fail_mod)
                    cur.sort()
            for z in rev_in.get(y, ()):
                if z not in seen:
                    q.append(z)

    for fm in list(failed):
        propagate_blocked(fm)

    ndep = {}
    ready_heap = []
    for m in rebuild_set:
        if m in done or m in failed or m in blocked:
            continue
        rem = sum(1 for d in deps_in[m] if d not in done)
        ndep[m] = rem
        if rem == 0:
            heapq.heappush(ready_heap, m)

    def write_summary_and_tables(final: bool = False):
        free_gib = shutil.disk_usage(BUILD_DIR).free / (1024 ** 3)
        elapsed_s = time.monotonic() - start_mono
        n_total = len(rebuild_set)
        n_done = len(done)
        n_failed = len(failed)
        n_blocked = len(blocked)
        n_inflight = len(in_flight)
        n_rem = n_total - n_done - n_failed - n_blocked

        lines = [
            f"updated_utc: {utc_now()}",
            f"status: {st['status']}",
            f"elapsed_s: {elapsed_s:.1f}",
            f"free_disk_gib: {free_gib:.2f} (floor {DISK_FLOOR_GIB} GiB)",
            f"total: {n_total} | done: {n_done} | failed: {n_failed} | blocked: {n_blocked} | remaining: {n_rem} | in_flight: {n_inflight}",
        ]
        if failed:
            lines.append("recent_failures:")
            for fm in sorted(failed)[-10:]:
                r = records.get(fm, {})
                err0 = (r.get("error_lines") or [""])[0]
                lines.append(f"  {fm} ({mods[fm]['lane']}): exit={r.get('exit')} {sanitize_tsv(err0)[:160]}")
        atomic_write(BUILD_DIR / "SUMMARY.txt", "\n".join(lines) + "\n")

        mod_lines = ["module\tlane\tstatus\tdetail"]
        rec_lines = ["module\tlane\tstatus\texit\twall_s\tpeak_rss_kb\tswap_kb\tsha256\tblocked_by\terror_lines"]
        for m in sorted(rebuild_set):
            ln = mods[m]["lane"]
            sh = mods[m]["sha256"]
            if m in done:
                r = records.get(m, {})
                mod_lines.append(
                    f"{m}\t{ln}\tpassed\texit=0 wall={r.get('wall_s', 0):.2f}s rss={r.get('peak_rss_kb', 0)}KiB swap={r.get('swap_kb', 0)}KiB sha256={sh}"
                )
                rec_lines.append(
                    f"{m}\t{ln}\tpassed\t0\t{r.get('wall_s', 0):.2f}\t{r.get('peak_rss_kb', 0)}\t{r.get('swap_kb', 0)}\t{sh}\t\t"
                )
            elif m in failed:
                r = records.get(m, {})
                errs = r.get("error_lines") or []
                first_err = sanitize_tsv(errs[0]) if errs else ""
                all_errs = sanitize_tsv(" | ".join(errs))
                mod_lines.append(
                    f"{m}\t{ln}\tfailed\texit={r.get('exit', -1)} wall={r.get('wall_s', 0):.2f}s rss={r.get('peak_rss_kb', 0)}KiB swap={r.get('swap_kb', 0)}KiB sha256={sh} error={first_err}"
                )
                rec_lines.append(
                    f"{m}\t{ln}\tfailed\t{r.get('exit', -1)}\t{r.get('wall_s', 0):.2f}\t{r.get('peak_rss_kb', 0)}\t{r.get('swap_kb', 0)}\t{sh}\t\t{all_errs}"
                )
            elif m in blocked:
                bstr = ",".join(blocked[m])
                mod_lines.append(f"{m}\t{ln}\tblocked\tblocked by {bstr}")
                rec_lines.append(f"{m}\t{ln}\tblocked\t\t\t\t\t{sh}\t{bstr}\t")
            else:
                mod_lines.append(f"{m}\t{ln}\tpending\t")
        atomic_write(BUILD_DIR / "MODULES.tsv", "\n".join(mod_lines) + "\n")
        atomic_write(BUILD_DIR / "RECEIPTS.tsv", "\n".join(rec_lines) + "\n")

        if final or failed:
            rows = []
            for fm in failed:
                cnt = sum(1 for b_roots in blocked.values() if fm in b_roots)
                r = records.get(fm, {})
                errs = r.get("error_lines") or []
                first_err = sanitize_tsv(errs[0]) if errs else ""
                rows.append((cnt, fm, mods[fm]["lane"], first_err))
            rows.sort(key=lambda x: (-x[0], x[1]))
            blines = ["module\tlane\tfirst_error\tblocked_dependants"]
            for cnt, fm, ln, first_err in rows:
                blines.append(f"{fm}\t{ln}\t{first_err}\t{cnt}")
            atomic_write(BUILD_DIR / "BREAKAGE.tsv", "\n".join(blines) + "\n")

    def save_walk():
        st["done"] = sorted(done)
        st["failed"] = sorted(failed)
        st["blocked"] = {k: sorted(v) for k, v in sorted(blocked.items())}
        st["records"] = records
        st["updated_utc"] = utc_now()
        atomic_write(walk_path, json.dumps(st, indent=1))

    def handle_signal(signum, _frame):
        stop_code[0] = 128 + signum
        stop_event.set()
        with state_lock:
            units = list(active_units)
        for u in units:
            subprocess.run(["systemctl", "--user", "stop", u], capture_output=True)

    signal.signal(signal.SIGTERM, handle_signal)
    signal.signal(signal.SIGINT, handle_signal)

    ticker_stop = threading.Event()
    def ticker():
        while not ticker_stop.wait(SUMMARY_INTERVAL_S):
            with state_lock:
                write_summary_and_tables(final=False)
    threading.Thread(target=ticker, daemon=True).start()

    def compile_one(mod: str, attempt_id: int) -> dict:
        info = mods[mod]
        source = src_dir / (mod.replace(".", "/") + ".lean")
        actual_sha = hashlib.sha256(source.read_bytes()).hexdigest()
        assert actual_sha == info["sha256"], f"Source hash mismatch for {mod}"

        out_olean = obj_dir / (mod.replace(".", "/") + ".olean")
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        if out_olean.exists():
            out_olean.unlink()

        attempt = f"{UNIT_PREFIX}-{attempt_id:05d}"
        rcpt = receipts_dir / attempt
        rcpt.mkdir(parents=True, exist_ok=True)
        unit_name = f"{UNIT_PREFIX}-{attempt_id:05d}-{os.getpid()}.scope"

        free_now = shutil.disk_usage(BUILD_DIR).free
        if free_now < DISK_FLOOR_BYTES:
            stop_code[0] = 28
            stop_event.set()
            return {"module": mod, "aborted": True, "reason": f"disk below floor ({free_now / 2**30:.2f} GiB)"}

        with turn_lock:
            if stop_event.is_set():
                return {"module": mod, "aborted": True, "reason": "stop requested"}
            subprocess.run(["bash", str(TURN_SH)], env=env, check=True)
            time.sleep(0.5)
        t_compile_start = time.monotonic()

        cmd = [
            str(LEAN_BIN),
            f"--root={src_dir}",
            "-j1",
            "-M7000",
            "-DElab.async=false",
            *info.get("extra", []),
            "-o",
            str(out_olean),
            str(source),
        ]
        (rcpt / "argv.txt").write_text("\n".join(cmd) + "\n", encoding="utf-8")

        inner = (
            'R="$1"; TO="$2"; shift 2; '
            'cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); '
            'for f in memory.high memory.max memory.swap.max pids.max; do '
            '  [ -r "$cg/$f" ] && echo "$f $(cat "$cg/$f")"; '
            'done > "$R/limits.txt"; '
            '/usr/bin/time -v -o "$R/time.log" timeout "$TO" "$@" > "$R/stdout.log" 2> "$R/stderr.log"; '
            'rc=$?; echo "$rc" > "$R/exit"; '
            '[ -r "$cg/memory.peak" ] && cat "$cg/memory.peak" > "$R/cgroup_memory_peak" 2>/dev/null || true; '
            'if [ -r "$cg/memory.swap.peak" ]; then cat "$cg/memory.swap.peak" > "$R/cgroup_swap_peak" 2>/dev/null || true; '
            'elif [ -r "$cg/memory.swap.current" ]; then cat "$cg/memory.swap.current" > "$R/cgroup_swap_peak" 2>/dev/null || true; fi; '
            '[ -r "$cg/memory.events" ] && cat "$cg/memory.events" > "$R/memory_events" 2>/dev/null || true; '
            'exit "$rc"'
        )

        with state_lock:
            active_units.add(unit_name)
        try:
            proc = subprocess.run(
                [
                    "systemd-run", "--user", "--scope",
                    "--unit", unit_name,
                    "-p", "MemoryAccounting=yes",
                    "-p", "MemoryHigh=6G",
                    "-p", "MemoryMax=8G",
                    "-p", "MemorySwapMax=0",
                    "-p", "TasksMax=256",
                    "bash", "-c", inner, "_", str(rcpt), str(TIMEOUT_S), *cmd,
                ],
                cwd=src_dir,
                env=env,
                capture_output=True,
                text=True,
            )
        finally:
            with state_lock:
                active_units.discard(unit_name)

        wall_s = time.monotonic() - t_compile_start
        stdout = (rcpt / "stdout.log").read_text(errors="replace") if (rcpt / "stdout.log").exists() else ""
        stderr = (rcpt / "stderr.log").read_text(errors="replace") if (rcpt / "stderr.log").exists() else ""
        tlog = (rcpt / "time.log").read_text(errors="replace") if (rcpt / "time.log").exists() else ""
        rss_kb, swaps = parse_time_log(tlog)
        ok = proc.returncode == 0 and out_olean.exists()
        if not ok and out_olean.exists():
            out_olean.unlink()
        return {
            "module": mod,
            "attempt": attempt,
            "ok": ok,
            "exit": proc.returncode,
            "wall_s": round(wall_s, 2),
            "peak_rss_kb": rss_kb,
            "swap_kb": swaps,
            "sha256": info["sha256"],
            "olean_sha256": hashlib.sha256(out_olean.read_bytes()).hexdigest() if ok else "",
            "error_lines": [] if ok else extract_error_lines(stdout, stderr, proc.returncode),
        }

    try:
        with cf.ThreadPoolExecutor(max_workers=MAX_WORKERS) as ex:
            futures = {}
            while True:
                with state_lock:
                    while not stop_event.is_set() and ready_heap and len(futures) < MAX_WORKERS:
                        m = heapq.heappop(ready_heap)
                        if m in done or m in failed or m in blocked or m in in_flight:
                            continue
                        st["counter"] += 1
                        in_flight.add(m)
                        futures[ex.submit(compile_one, m, st["counter"])] = m
                if not futures:
                    break
                fin, _ = cf.wait(list(futures.keys()), return_when=cf.FIRST_COMPLETED)
                for fu in fin:
                    m = futures.pop(fu)
                    res = fu.result()
                    with state_lock:
                        in_flight.discard(m)
                        if res.get("aborted"):
                            continue
                        records[m] = res
                        if res["ok"]:
                            done.add(m)
                            for y in rev_in.get(m, ()):
                                if y in ndep:
                                    ndep[y] -= 1
                                    if ndep[y] == 0 and y not in done and y not in failed and y not in blocked:
                                        heapq.heappush(ready_heap, y)
                        else:
                            failed.add(m)
                            propagate_blocked(m)
                        save_walk()
                        if (len(done) + len(failed)) % 25 == 0 or not res["ok"]:
                            write_summary_and_tables(final=False)
    finally:
        ticker_stop.set()

    with state_lock:
        if stop_event.is_set() and stop_code[0] != 0:
            st["status"] = f"stopped-{stop_code[0]}"
            save_walk()
            write_summary_and_tables(final=True)
            atomic_write(BUILD_DIR / f"EXIT-{stop_code[0]}", f"{utc_now()} stopped code={stop_code[0]}\n")
            sys.exit(stop_code[0])
        else:
            st["status"] = "done"
            st["finished_utc"] = utc_now()
            st["free_bytes_end"] = shutil.disk_usage(BUILD_DIR).free
            save_walk()
            write_summary_and_tables(final=True)
            obj_lines = [
                f"{records[m]['olean_sha256']}  objects/{m.replace('.', '/')}.olean"
                for m in sorted(done)
                if records.get(m, {}).get("olean_sha256")
            ]
            atomic_write(BUILD_DIR / "OBJECTS.sha256", "\n".join(obj_lines) + "\n")
            atomic_write(
                BUILD_DIR / "DONE",
                f"{utc_now()} done={len(done)} failed={len(failed)} blocked={len(blocked)} total={len(rebuild_set)} free_gib={st['free_bytes_end'] / 2**30:.2f}\n",
            )


if __name__ == "__main__":
    main()
