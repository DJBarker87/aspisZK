#!/usr/bin/env python3
"""Rebuild the namespace-closed V2-PIN-5 dependent cone for clientproof8
after replacing `core.result.Result.is_err` and `core.num.{U8,U32}.reverse_bits`
in `AspisV2/FunsExternal.lean` and `AspisV2Prover/FunsExternal.lean`.

Every package compiles into its own fresh object directory (`pin5_cone8/lib`,
`vref8/lib`, `main_cone8/lib`, `bal8/lib`, `join8/lib`) under
`systemd-run --user --scope` with `MemoryHigh=6G`, `MemoryMax=8G`,
`MemorySwapMax=0`, and `-j1` per Lean process. Read-only upstream caches
(`PIN5_BASE`, `VREF`, `MAIN`, `COUPLING15`, `BCHLINK_LIB`, `AENEAS_LEAN`)
are never modified.

In `join8`, the flat module `Running.lean` (`V2.Coupling`) collides in
filename with `PIN5_BASE`/`VREF`'s `Running.lean` (`V2.Refine`), which is
imported transitively by `compose.Experiment`. Staging `join8/src` renames
that file to `RunningC15.lean` (identical definitions and proofs, updating
the three `import Running` lines in `Layout14`, `Cut13`, and `Stopping`) so
that `compose.Experiment` and `Bound15` can be imported together.
"""
from __future__ import annotations

import hashlib
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path


def env_path(name: str) -> Path:
    val = os.environ.get(name)
    if not val:
        raise SystemExit(f"Missing required environment variable: {name}")
    return Path(val).resolve()


def main() -> None:
    dry_run = "--dry-run" in sys.argv[1:]
    work = Path.cwd().resolve()
    pin5 = env_path("PIN5_BASE")
    main_dir = env_path("MAIN")
    vref_dir = Path(os.environ.get("VREF", str(main_dir.parent / "vref"))).resolve()
    c15 = env_path("COUPLING15")
    aeneas = env_path("AENEAS_LEAN")
    bch = env_path("BCHLINK_LIB")
    lean_bin = str(env_path("LEAN_BIN_DIR"))
    max_workers = int(os.environ.get("CONE_WORKERS", "3"))
    assert 1 <= max_workers <= 3, max_workers

    base_lp = [str(bch), str(aeneas / ".lake/build/lib/lean")]
    for pkg in sorted((aeneas / ".lake/packages").iterdir()):
        d = pkg / ".lake/build/lib/lean"
        if d.is_dir():
            base_lp.append(str(d))
    base_lp_str = ":".join(base_lp)

    def load_imports(root: Path) -> dict[str, set[str]]:
        out: dict[str, set[str]] = {}
        for p in root.rglob("*.lean"):
            mod = ".".join(p.relative_to(root).with_suffix("").parts)
            text = p.read_text(errors="ignore")
            out[mod] = set(re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", text, re.M))
        return out

    ip = load_imports(pin5 / "src")
    iv = load_imports(vref_dir / "src")
    im = load_imports(main_dir / "src")
    ib = load_imports(c15 / "bal/src")
    ij = load_imports(c15 / "join/src")

    def ancestors(graph: dict[str, set[str]], start: list[str]) -> set[str]:
        vis = set(start)
        stack = list(start)
        while stack:
            u = stack.pop()
            for v in graph.get(u, ()):
                if v in graph and v not in vis:
                    vis.add(v)
                    stack.append(v)
        return vis

    def cone_within(graph: dict[str, set[str]], seeds: set[str], allowed: set[str]) -> set[str]:
        dirty = set(seeds) & allowed
        changed = True
        while changed:
            changed = False
            for m in allowed:
                if m not in dirty and (graph.get(m, set()) & dirty):
                    dirty.add(m)
                    changed = True
        return dirty

    skip = {
        "AspisV2.TypesExternal", "AspisV2.Types", "AspisV2.FunsExternal", "AspisV2.Funs",
        "AspisV2Prover.TypesExternal", "AspisV2Prover.Types", "AspisV2Prover.FunsExternal", "AspisV2Prover.Funs",
    }
    seeds = {"AspisV2.FunsExternal", "AspisV2Prover.FunsExternal"}

    # 1. PIN5_BASE cone (prover/privacy/model cone without VREF overlays)
    g_p = {**im, **ip, **ib, **ij}
    targets_all = ["Bound15", "Correspondence15", "Outer15", "compose.Experiment", "AttemptComposeRefine", "f10.Canonical"]
    anc_p = ancestors(g_p, targets_all)
    dirty_p = cone_within(g_p, seeds, anc_p)
    dirty_ns_p = {m.split(".")[0] for m in dirty_p if "." in m}
    reb_p = cone_within(g_p, dirty_p | {m for m in anc_p if "." in m and m.split(".")[0] in dirty_ns_p}, anc_p)
    pin5_mods = sorted(m for m in (reb_p - skip) if m in ip and m not in ib and m not in ij)

    # 2. VREF cone for compose.Experiment (all VREF overlays + iff/rev/fwd8, namespace-closed)
    vref_mods = sorted(m for m in set(iv) - skip)

    # 3. MAIN-only cone (compose.*, f10.*, funds2.*, funds5.*, AspisV2Pool.*, prover refine)
    g_full = {**ip, **iv, **im, **ib, **ij}
    anc_full = ancestors(g_full, targets_all)
    dirty_full = cone_within(g_full, seeds | set(vref_mods), anc_full)
    dirty_ns_full = {m.split(".")[0] for m in dirty_full if "." in m}
    reb_full = cone_within(
        g_full,
        dirty_full | {m for m in anc_full if "." in m and m.split(".")[0] in dirty_ns_full},
        anc_full,
    )
    main_mods = sorted(m for m in (reb_full - skip) if m in im and m not in ip and m not in iv)
    bal_mods = sorted(m for m in (reb_p - skip) if m in ib)
    join_mods = sorted(m for m in (reb_p - skip) if m in ij)

    print(
        f"Cone sizes: pin5={len(pin5_mods)} vref={len(vref_mods)} "
        f"main={len(main_mods)} bal={len(bal_mods)} join={len(join_mods)}",
        flush=True,
    )
    if dry_run:
        return

    def build_pkg(
        pkg_name: str,
        mods: list[str],
        src_root_in: Path,
        graph: dict[str, set[str]],
        lp_str: str,
        rename_running: bool = False,
    ) -> None:
        pkg = work / pkg_name
        (pkg / "src").mkdir(parents=True, exist_ok=True)
        (pkg / "lib").mkdir(parents=True, exist_ok=True)
        (pkg / "logs").mkdir(parents=True, exist_ok=True)
        (pkg / "lakefile.toml").write_text(f'name = "{pkg_name}"\n')
        b3_src = src_root_in.parent / "b3replay"
        b3_dst = pkg / "b3replay"
        if b3_src.is_dir() and not b3_dst.exists():
            shutil.copytree(b3_src, b3_dst)

        def out_mod(m: str) -> str:
            return "RunningC15" if (rename_running and m == "Running") else m

        out_mods = [out_mod(m) for m in mods]
        out_set = set(out_mods)
        for m in mods:
            om = out_mod(m)
            rel_in = m.replace(".", "/") + ".lean"
            rel_out = om.replace(".", "/") + ".lean"
            dst = pkg / "src" / rel_out
            dst.parent.mkdir(parents=True, exist_ok=True)
            text = (src_root_in / rel_in).read_text()
            if rename_running and re.search(r"^import Running\b", text, re.M):
                text = re.sub(r"^import Running\b", "import RunningC15", text, flags=re.M)
            dst.write_text(text)
            (pkg / "lib" / rel_out).parent.mkdir(parents=True, exist_ok=True)
            (pkg / "logs" / rel_out).parent.mkdir(parents=True, exist_ok=True)

        def pkg_deps(m: str) -> set[str]:
            res: set[str] = set()
            vis: set[str] = set()
            stack = list(graph.get(m, ()))
            while stack:
                u = stack.pop()
                if u in vis:
                    continue
                vis.add(u)
                ou = out_mod(u)
                if ou in out_set:
                    res.add(ou)
                else:
                    for v in g_full.get(u, ()):
                        if v not in vis:
                            stack.append(v)
            return res

        deps = {out_mod(m): pkg_deps(m) for m in mods}
        done: set[str] = set()
        for om in out_mods:
            rel = om.replace(".", "/")
            if (pkg / "lib" / (rel + ".olean")).exists() and (pkg / "logs" / (rel + ".time")).exists():
                done.add(om)
        pending = set(out_mods) - done
        print(f"[{pkg_name}] total={len(out_mods)} already_done={len(done)} to_build={len(pending)}", flush=True)

        env = dict(os.environ)
        env["PATH"] = lean_bin + ":" + env["PATH"]
        env["LEAN_PATH"] = f"{pkg}/lib:{lp_str}"

        def compile_one(m: str) -> tuple[str, int, str]:
            rel = m.replace(".", "/")
            f = f"src/{rel}.lean"
            sha = hashlib.sha256((pkg / f).read_bytes()).hexdigest()
            cmd = [
                "systemd-run", "--user", "--scope", "-q",
                "-p", "MemoryHigh=6G", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0",
                "/usr/bin/time", "-o", f"logs/{rel}.time", "-f", f"{m}\t%x\t%e\t%M\t%W\t{sha}",
                "lake", "env", "lean", "-j1", "-M7000", "-DElab.async=false",
                "--root=src", "-o", f"lib/{rel}.olean", f,
            ]
            with open(pkg / f"logs/{rel}.log", "wb") as lf:
                r = subprocess.run(cmd, cwd=pkg, env=env, stdout=lf, stderr=subprocess.STDOUT)
            if r.returncode != 0:
                tail = (pkg / f"logs/{rel}.log").read_text(errors="ignore")[:1500]
                return m, r.returncode, tail
            return m, 0, (pkg / f"logs/{rel}.time").read_text().strip()

        t0 = time.time()
        in_flight: dict = {}
        failed: list[str] = []
        with ThreadPoolExecutor(max_workers=max_workers) as ex:
            while pending or in_flight:
                ready = [m for m in sorted(pending) if deps[m] <= done]
                while ready and len(in_flight) < max_workers:
                    m = ready.pop(0)
                    pending.remove(m)
                    in_flight[ex.submit(compile_one, m)] = m
                if not in_flight:
                    if pending:
                        raise RuntimeError(f"[{pkg_name}] Deadlock! pending={list(pending)[:10]}")
                    break
                done_futs, _ = wait(in_flight.keys(), return_when=FIRST_COMPLETED)
                for fut in done_futs:
                    m = in_flight.pop(fut)
                    mod, rc, info = fut.result()
                    if rc != 0:
                        print(f"[{pkg_name}] FAIL {mod} rc={rc}:\n{info}", flush=True)
                        failed.append(mod)
                    else:
                        done.add(mod)
                        if len(done) % 25 == 0 or len(done) == len(out_mods):
                            print(f"[{pkg_name}] {len(done)}/{len(out_mods)} ({time.time()-t0:.1f}s)", flush=True)
                if failed:
                    raise SystemExit(f"[{pkg_name}] Aborting due to failures: {failed}")
        print(f"[{pkg_name}] DONE {len(done)}/{len(out_mods)} in {time.time()-t0:.1f}s", flush=True)

    build_pkg("pin5_cone8", pin5_mods, pin5 / "src", ip, f"{work}/ext8/lib:{pin5}/lib:{base_lp_str}")
    build_pkg("vref8", vref_mods, vref_dir / "src", iv, f"{work}/pin5_cone8/lib:{work}/ext8/lib:{pin5}/lib:{base_lp_str}")
    build_pkg("main_cone8", main_mods, main_dir / "src", im, f"{work}/vref8/lib:{work}/pin5_cone8/lib:{work}/ext8/lib:{pin5}/lib:{main_dir}/lib:{base_lp_str}")
    build_pkg("bal8", bal_mods, c15 / "bal/src", ib, f"{work}/main_cone8/lib:{work}/vref8/lib:{work}/pin5_cone8/lib:{work}/ext8/lib:{pin5}/lib:{main_dir}/lib:{base_lp_str}")
    build_pkg(
        "join8",
        join_mods,
        c15 / "join/src",
        ij,
        f"{work}/bal8/lib:{work}/main_cone8/lib:{work}/vref8/lib:{work}/pin5_cone8/lib:{work}/ext8/lib:{pin5}/lib:{main_dir}/lib:{base_lp_str}",
        rename_running=True,
    )


if __name__ == "__main__":
    main()
