#!/usr/bin/env python3
"""Compile a set of Lean modules of one package into its own object directory.

Usage: build_modules.py PKG_DIR LEAN_PATH_TAIL MODULES_FILE [--workers N]

PKG_DIR holds src/, lib/ and logs/.  MODULES_FILE lists one module name per line.  Each module is
compiled with `lean -j1 -M7000 -DElab.async=false` inside its own systemd scope (MemoryHigh=6G,
MemoryMax=8G, MemorySwapMax=0), in dependency order (imports restricted to the listed modules),
at most N at a time.  The per-module receipt logs/<path>.time has the columns
module, exit status, wall seconds, peak RSS in KiB, swaps, sha256 of the source.
A module whose receipt carries the current source digest and exit 0, and whose listed imports are all skipped
in the same way, is skipped only with --resume.
"""
import hashlib, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

args = [a for a in sys.argv[1:] if not a.startswith("--")]
pkg = Path(args[0]).resolve()
tail = args[1]
mods = [l.strip() for l in Path(args[2]).read_text().splitlines() if l.strip()]
workers = 2
resume = "--resume" in sys.argv
if "--workers" in sys.argv:
    workers = int(sys.argv[sys.argv.index("--workers") + 1])
assert 1 <= workers <= 3
lean = Path(os.environ["LEAN_BIN_DIR"]) / "lean"
mset = set(mods)


def path_of(m, ext):
    return m.replace(".", "/") + ext


deps = {}
for m in mods:
    text = (pkg / "src" / path_of(m, ".lean")).read_text(errors="ignore")
    deps[m] = {x for x in re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.']+)", text, re.M) if x in mset}

env = dict(os.environ)
env["LEAN_PATH"] = f"{pkg}/lib:{tail}"
(pkg / "lib").mkdir(exist_ok=True)
(pkg / "logs").mkdir(exist_ok=True)
done = set()
if resume:
    for m in mods:
        t = pkg / "logs" / path_of(m, ".time")
        o = pkg / "lib" / path_of(m, ".olean")
        if t.is_file() and o.is_file():
            cols = t.read_text().strip().split("\t")
            sha = hashlib.sha256((pkg / "src" / path_of(m, ".lean")).read_bytes()).hexdigest()
            if len(cols) == 6 and cols[1] == "0" and cols[5] == sha:
                done.add(m)
# A module is reused only if every listed import is reused too: a changed source invalidates its dependents.
changed = True
while changed:
    changed = False
    for m in list(done):
        if not deps[m] <= done:
            done.discard(m)
            changed = True
pending = set(mods) - done
print(f"[{pkg.name}] total={len(mods)} skipped={len(done)} to_build={len(pending)} workers={workers}", flush=True)


def compile_one(m):
    rel = path_of(m, "")
    sha = hashlib.sha256((pkg / "src" / (rel + ".lean")).read_bytes()).hexdigest()
    (pkg / "lib" / rel).parent.mkdir(parents=True, exist_ok=True)
    (pkg / "logs" / rel).parent.mkdir(parents=True, exist_ok=True)
    cmd = ["systemd-run", "--user", "--scope", "-q", "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G",
           "-p", "MemorySwapMax=0",
           "/usr/bin/time", "-o", f"logs/{rel}.time", "-f", f"{m}\t%x\t%e\t%M\t%W\t{sha}",
           str(lean), "-j1", "-M7000", "-DElab.async=false", "--root=src",
           "-o", f"lib/{rel}.olean", f"src/{rel}.lean"]
    with open(pkg / f"logs/{rel}.log", "wb") as lf:
        r = subprocess.run(cmd, cwd=pkg, env=env, stdout=lf, stderr=subprocess.STDOUT)
    log = (pkg / f"logs/{rel}.log").read_text(errors="ignore")
    if r.returncode != 0:
        return m, r.returncode, log[:2500]
    if re.search(r"sorryAx|declaration uses 'sorry'|: error:|ofReduceBool|trustCompiler", log):
        return m, 99, log[:2500]
    return m, 0, ""


t0 = time.time()
running = {}
failed = []
with ThreadPoolExecutor(max_workers=workers) as ex:
    while pending or running:
        ready = [m for m in sorted(pending) if deps[m] <= done]
        while ready and len(running) < workers and not failed:
            m = ready.pop(0)
            pending.remove(m)
            running[ex.submit(compile_one, m)] = m
        if not running:
            if pending and not failed:
                raise SystemExit(f"[{pkg.name}] deadlock: {sorted(pending)[:10]}")
            break
        fin, _ = wait(running, return_when=FIRST_COMPLETED)
        for f in fin:
            m = running.pop(f)
            _, rc, info = f.result()
            if rc:
                print(f"[{pkg.name}] FAIL {m} rc={rc}\n{info}", flush=True)
                failed.append(m)
            else:
                done.add(m)
                if len(done) % 25 == 0:
                    print(f"[{pkg.name}] {len(done)}/{len(mods)} ({time.time()-t0:.0f}s)", flush=True)
        if failed and not running:
            break
if failed:
    raise SystemExit(f"[{pkg.name}] failed: {failed}")
print(f"[{pkg.name}] DONE {len(done)}/{len(mods)} in {time.time()-t0:.0f}s", flush=True)
