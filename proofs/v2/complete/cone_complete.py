#!/usr/bin/env python3
"""Build the clean V2-PIN-6 dependent cone for `docs/v2-128/complete/` joining:
  - `ext`: pinned V2-PIN-6 `AspisV2` (`6449e344`) and `AspisV2Prover` (`16506334`)
    with faithful value-only externals from `arith/externals_arith.py`
  - `pin5_cone`: namespace-closed dirty cone of `PIN5_BASE` (excluding `vref` overrides)
  - `vref`: V2-PIN-6 verifier refinement (`rev/*`, `fwd8/*`, `iff/TopIff`)
  - `bal`: balanced `B12*` / `Guard12` / `Model12` hierarchy
  - `join`: `coupling15` modules (with `Running` renamed to `RunningC15` to avoid
    colliding with `vref`'s `Running`)
  - `p5b`: `prover-refine5` with tightened 262,144-byte `ReserveElemSize`
  - `arith`: `ArithDecision`, `OrderedBound15`, `ArithReplay`, `ArithOpening`, `ArithStdLib`
  - `complete`: `docs/v2-128/complete/*.lean`

Every package compiles into its own fresh object directory under
`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`
with `-j1 -M7000 -DElab.async=false` per Lean process. Read-only upstream caches
are never modified.
"""
from __future__ import annotations

import hashlib
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path

B12_REWRITES = {
    "import Priv3.Priv.P12.Wire": "import B12P12Wire",
    "import Priv3.Priv.P12.FinalRounds": "import B12P12FinalRounds",
    "import Priv3.Priv.P12.Capacity": "import B12P12Capacity",
    "import Priv3.LogUpPole": "import B12LogUpPole",
    "import Priv3.Priv.P14.Owner": "import B12P14Owner",
    "import Priv3.LazyCampaign": "import B12LazyCampaign",
    "import Priv3.Priv.P15.FreeDisjoint": "import B12P15FreeDisjoint",
    "import Priv3.Priv.P11.PublicReads": "import B12P11PublicReads",
    "import Priv3.Priv.P14.Causal": "import B12P14Causal",
}


def env_path(name: str) -> Path:
    val = os.environ.get(name)
    if not val:
        raise SystemExit(f"Missing required environment variable: {name}")
    return Path(val).resolve()


def load_imports(root: Path) -> dict[str, set[str]]:
    out: dict[str, set[str]] = {}
    for p in root.rglob("*.lean"):
        mod = ".".join(p.relative_to(root).with_suffix("").parts)
        text = p.read_text(errors="ignore")
        out[mod] = set(re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", text, re.M))
    return out


def ancestors(graph: dict[str, set[str]], starts: list[str]) -> set[str]:
    vis = set(s for s in starts if s in graph)
    stack = list(vis)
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


def rewrite_running_import(text: str) -> str:
    return re.sub(r"^import Running\b", "import RunningC15", text, flags=re.M)


def main() -> None:
    dry_run = "--dry-run" in sys.argv[1:]
    base_only = "--base-only" in sys.argv[1:]
    work = Path.cwd().resolve()
    pin5 = env_path("PIN5_BASE")
    main_dir = env_path("MAIN")
    vref_src = env_path("VREF_SRC")
    bal_src = env_path("BAL_SRC")
    join_src_in = env_path("JOIN_SRC")
    v2_dir = env_path("V2_DIR")
    aeneas = env_path("AENEAS_LEAN")
    bch = env_path("BCHLINK_LIB")
    lean_bin = str(env_path("LEAN_BIN_DIR"))
    max_workers = int(os.environ.get("CONE_WORKERS", "2"))
    assert 1 <= max_workers <= 3, max_workers

    base_lp = [str(bch), str(aeneas / ".lake/build/lib/lean")]
    for pkg in sorted((aeneas / ".lake/packages").iterdir()):
        d = pkg / ".lake/build/lib/lean"
        if d.is_dir():
            base_lp.append(str(d))
    base_lp_str = ":".join(base_lp)

    # 0. Stage ext (AspisV2 + AspisV2Prover with faithful value-only externals)
    ext_dir = work / "ext"
    (ext_dir / "src").mkdir(parents=True, exist_ok=True)
    (ext_dir / "lib").mkdir(parents=True, exist_ok=True)
    (ext_dir / "logs").mkdir(parents=True, exist_ok=True)
    (ext_dir / "lakefile.toml").write_text('name = "ext"\n')
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/externals_arith.py"), str(pin5 / "src"), str(ext_dir / "src")],
        check=True,
    )
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/externals_arith.py"), "--check", str(pin5 / "src"), str(ext_dir / "src")],
        check=True,
    )
    funs_prover = ext_dir / "src/AspisV2Prover/Funs.lean"

    # Stage join with Running -> RunningC15 so vref's Running never collides
    join_dir = work / "join"
    join_src = join_dir / "src"
    join_src.mkdir(parents=True, exist_ok=True)
    for f in join_src_in.glob("*.lean"):
        name = "RunningC15.lean" if f.name == "Running.lean" else f.name
        (join_src / name).write_text(rewrite_running_import(f.read_text()))

    # Stage p5b sources (from current repo prover-refine5 with tightened TryReserveExactSpec)
    p5b_dir = work / "p5b"
    p5b_src = p5b_dir / "src"
    p5b_src.mkdir(parents=True, exist_ok=True)
    for f in (v2_dir / "prover-refine5").glob("*.lean"):
        txt = f.read_text()
        for old, new in B12_REWRITES.items():
            txt = txt.replace(old, new)
        (p5b_src / f.name).write_text(txt)
    ckpt = main_dir / "src/Checkpoints6.lean"
    if not ckpt.exists():
        raise SystemExit(f"Missing Checkpoints6.lean at {ckpt}")
    (p5b_src / "Checkpoints6.lean").write_bytes(ckpt.read_bytes())

    # Stage arith sources (with Running -> RunningC15 rewrite)
    arith_dir = work / "arith"
    arith_src = arith_dir / "src"
    arith_src.mkdir(parents=True, exist_ok=True)
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/stage_geometry.py"), str(arith_src), str(funs_prover)],
        check=True,
    )
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/stage_terminal.py"), str(arith_src), str(funs_prover)],
        check=True,
    )
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/stage.py"), str(arith_src)],
        check=True,
    )
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/stage_replay.py"), str(arith_src), str(funs_prover)],
        check=True,
    )
    subprocess.run(
        [sys.executable, "-B", str(v2_dir / "arith/stage_replay.py"), "--check", str(arith_src), str(funs_prover)],
        check=True,
    )
    for f in arith_src.glob("*.lean"):
        txt = f.read_text()
        new_txt = rewrite_running_import(txt)
        if new_txt != txt:
            f.write_text(new_txt)

    # Load full import graph
    ip = load_imports(pin5 / "src")
    iv = load_imports(vref_src)
    im = load_imports(main_dir / "src")
    ib = load_imports(bal_src)
    ij = load_imports(join_src)
    ip5 = load_imports(p5b_src)
    ia = load_imports(arith_src)

    skip_ext = {
        "AspisV2.TypesExternal", "AspisV2.Types", "AspisV2.FunsExternal", "AspisV2.Funs",
        "AspisV2Prover.TypesExternal", "AspisV2Prover.Types", "AspisV2Prover.FunsExternal", "AspisV2Prover.Funs",
    }

    g_full = {**im, **ip, **iv, **ib, **ij, **ip5, **ia}
    roots = [
        "ArithDecision",
        "OrderedBound15",
        "ArithStdLib",
        "ArithPublish",
        "ArithSeparation",
        "iff.TopIff",
        "Priv3.Priv.P12.Certificates",
        "Guard12",
    ]
    anc = ancestors(g_full, roots)
    seeds = {"AspisV2.FunsExternal", "AspisV2Prover.TypesExternal", "AspisV2Prover.FunsExternal"}
    dirty = cone_within(g_full, seeds, anc)

    vref_set = set(iv) - skip_ext
    pv_candidates = {
        m for m in anc
        if (m in ip or m in vref_set) and m not in ib and m not in ij
        and m not in ip5 and m not in ia and m not in skip_ext
    }
    dirty_pv = (dirty & pv_candidates) | (vref_set & pv_candidates)
    dirty_ns = {m.split(".")[0] for m in dirty_pv if "." in m}
    pv_mods = sorted(
        cone_within(
            g_full,
            dirty_pv | {m for m in pv_candidates if "." in m and m.split(".")[0] in dirty_ns},
            pv_candidates,
        )
    )

    bal_candidates = {m for m in anc if m in ib}
    bal_mods = sorted(cone_within(g_full, dirty | set(pv_mods), bal_candidates))
    join_candidates = {m for m in anc if m in ij}
    join_mods = sorted(cone_within(g_full, dirty | set(pv_mods) | set(bal_mods), join_candidates))
    p5b_mods = sorted(m for m in anc if m in ip5)
    arith_mods = sorted(m for m in anc if m in ia)

    print(
        f"Cone sizes: pin5_vref={len(pv_mods)} bal={len(bal_mods)} "
        f"join={len(join_mods)} p5b={len(p5b_mods)} arith={len(arith_mods)}",
        flush=True,
    )
    if dry_run:
        return

    def build_pkg(
        pkg_name: str,
        mods: list[str],
        src_root_in: Path,
        lp_str: str,
        copy_src: bool = True,
        workers: int = max_workers,
        timeout_s: int = 360,
    ) -> None:
        pkg = work / pkg_name
        (pkg / "src").mkdir(parents=True, exist_ok=True)
        (pkg / "lib").mkdir(parents=True, exist_ok=True)
        (pkg / "logs").mkdir(parents=True, exist_ok=True)
        (pkg / "lakefile.toml").write_text(f'name = "{pkg_name}"\n')

        if copy_src:
            for m in mods:
                rel = m.replace(".", "/") + ".lean"
                dst = pkg / "src" / rel
                dst.parent.mkdir(parents=True, exist_ok=True)
                dst.write_bytes((src_root_in / rel).read_bytes())

        for m in mods:
            rel = m.replace(".", "/")
            (pkg / "lib" / rel).parent.mkdir(parents=True, exist_ok=True)
            (pkg / "logs" / rel).parent.mkdir(parents=True, exist_ok=True)

        mod_set = set(mods)
        pkg_graph = load_imports(pkg / "src")

        def pkg_deps(m: str) -> set[str]:
            res: set[str] = set()
            vis: set[str] = set()
            stack = list(pkg_graph.get(m, ()))
            while stack:
                u = stack.pop()
                if u in vis:
                    continue
                vis.add(u)
                if u in mod_set:
                    res.add(u)
                else:
                    for v in g_full.get(u, ()):
                        if v not in vis:
                            stack.append(v)
            return res

        deps = {m: pkg_deps(m) for m in mods}
        done: set[str] = set()
        for m in mods:
            rel = m.replace(".", "/")
            if (pkg / "lib" / (rel + ".olean")).exists() and (pkg / "logs" / (rel + ".time")).exists():
                done.add(m)
        pending = set(mods) - done
        print(f"[{pkg_name}] total={len(mods)} already_done={len(done)} to_build={len(pending)}", flush=True)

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
                "timeout", "-k", "5", str(timeout_s),
                "lake", "env", "lean", "-j1", "-M7000", "-DElab.async=false",
                "--root=src", "-o", f"lib/{rel}.olean", f,
            ]
            with open(pkg / f"logs/{rel}.log", "wb") as lf:
                r = subprocess.run(cmd, cwd=pkg, env=env, stdout=lf, stderr=subprocess.STDOUT)
            log_text = (pkg / f"logs/{rel}.log").read_text(errors="ignore")
            if r.returncode != 0:
                return m, r.returncode, log_text[:1500]
            if re.search(r"sorryAx|uses 'sorry'|: error:|ofReduceBool|trustCompiler", log_text):
                return m, 99, log_text[:1500]
            return m, 0, (pkg / f"logs/{rel}.time").read_text().strip()

        t0 = time.time()
        in_flight: dict = {}
        failed: list[str] = []
        with ThreadPoolExecutor(max_workers=workers) as ex:
            while pending or in_flight:
                ready = [m for m in sorted(pending) if deps[m] <= done]
                while ready and len(in_flight) < workers:
                    m = ready.pop(0)
                    pending.remove(m)
                    in_flight[ex.submit(compile_one, m)] = m
                if not in_flight:
                    if pending:
                        raise RuntimeError(f"[{pkg_name}] Deadlock! pending={sorted(pending)[:10]}")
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
                        if len(done) % 20 == 0 or len(done) == len(mods) or pkg_name in ("p5b", "arith", "complete"):
                            print(f"[{pkg_name}] {len(done)}/{len(mods)} {info}", flush=True)
                if failed:
                    raise SystemExit(f"[{pkg_name}] Aborting due to failures: {failed}")
        print(f"[{pkg_name}] DONE {len(done)}/{len(mods)} in {time.time()-t0:.1f}s", flush=True)

    ext_mods = [
        "AspisV2.TypesExternal", "AspisV2.Types", "AspisV2.FunsExternal", "AspisV2.Funs",
        "AspisV2Prover.TypesExternal", "AspisV2Prover.Types", "AspisV2Prover.FunsExternal", "AspisV2Prover.Funs",
    ]
    build_pkg("ext", ext_mods, ext_dir / "src", base_lp_str, copy_src=False, workers=1, timeout_s=300)

    # Stage unified pin5_vref (vref overrides pin5 where present)
    pv_dir = work / "pin5_vref"
    pv_src = pv_dir / "src"
    pv_src.mkdir(parents=True, exist_ok=True)
    for m in pv_mods:
        rel = m.replace(".", "/") + ".lean"
        src_p = (vref_src / rel) if (vref_src / rel).exists() else (pin5 / "src" / rel)
        dst_p = pv_src / rel
        dst_p.parent.mkdir(parents=True, exist_ok=True)
        dst_p.write_bytes(src_p.read_bytes())

    lp1 = f"{work}/ext/lib:{pin5}/lib:{base_lp_str}"
    build_pkg("pin5_vref", pv_mods, pv_src, lp1, copy_src=False)

    lp3 = f"{work}/pin5_vref/lib:{lp1}:{main_dir}/lib"
    build_pkg("bal", bal_mods, bal_src, lp3)

    lp4 = f"{work}/bal/lib:{lp3}"
    build_pkg("join", join_mods, join_src, lp4, copy_src=False)

    lp5 = f"{work}/join/lib:{lp4}"
    build_pkg("p5b", p5b_mods, p5b_src, lp5, copy_src=False)

    lp6 = f"{work}/p5b/lib:{lp5}"
    build_pkg("arith", arith_mods, arith_src, lp6, copy_src=False, workers=2, timeout_s=360)

    if base_only:
        return

    # Build docs/v2-128/complete/*.lean if any exist
    comp_in = v2_dir / "complete"
    comp_files = sorted(comp_in.glob("*.lean"))
    if comp_files:
        comp_dir = work / "complete"
        comp_src = comp_dir / "src"
        comp_src.mkdir(parents=True, exist_ok=True)
        for f in comp_files:
            (comp_src / f.name).write_text(rewrite_running_import(f.read_text()))
        ic = load_imports(comp_src)
        g_full.update(ic)
        comp_mods = sorted(ic.keys())
        lp7 = f"{work}/arith/lib:{lp6}"
        build_pkg("complete", comp_mods, comp_src, lp7, copy_src=False, workers=1, timeout_s=360)


if __name__ == "__main__":
    main()
