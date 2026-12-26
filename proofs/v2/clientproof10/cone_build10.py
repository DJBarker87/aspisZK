#!/usr/bin/env python3
"""Build the unified balanced-B12 + ARITH V2-PIN-5 dependent cone for clientproof10.

Extends `clientproof9/cone_build9.py`:
1. `pin5_below10`: PIN5_BASE modules below the B12 fork dirty from `ext10`
   (including `AspisV2Prover.TypesExternal` and all 13 faithful value-only stdlib defs).
2. `bal10`: all 102 balanced B12 modules (`Guard12`, `B12*`, `Normal12`, `Model12`).
3. `pin5_above10`: the 9 PIN5_BASE modules above the B12 fork (flat `B12*` names).
4. `vref10`: all VREF verifier-refinement modules.
5. `main_cone10`: all MAIN-only modules, overlaying the 6 tightened `RESERVE`
   (`262,144`-byte `ReserveElemSize`-restricted `TryReserveExactSpec` / `Reserve`)
   sources from `docs/v2-128/prover-refine5/` and `docs/v2-128/prover7/`, porting
   `compose/Live.lean` to balanced `Wire.interact12`, adding the `1 / 2^211`
   seed-collision loss to `compose/Experiment.lean` and `compose/Compose.lean`,
   and generalizing `MerkleTreeRefine..AttemptComposeRefine` to `OraclePair`.
6. `join10`: all `COUPLING15/join/src` modules (`Running` -> `RunningC15`).
7. `arith10`: all payment-independent `ARITH` prover modules (`ArithGeomShim`,
   `Contracts8..Rows11`, `ArithMaskBridge`, `Horner8..ArithTerminal`, `Replay*`,
   `MaskRoute..FieldValues`, `OrderedCampaign15`, `OrderedBound15`, and
   `ArithDraws..ArithDecision`), reusing `main_cone10`'s tightened `Contracts7`
   and `Evaluation7` with zero module collisions and zero broadened `2^25` reserve.

Every package compiles into its own fresh object directory under
`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0`.
Read-only upstream caches are never modified.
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

HERE = Path(__file__).resolve().parent
V2 = HERE.parent
ARITH_DIR = V2 / "arith"

# Import patching helpers directly from clientproof9/cone_build9.py
sys.path.insert(0, str(V2 / "clientproof9"))
import cone_build9 as cb9  # noqa: E402


def shared_lib(pkg: Path) -> None:
    """All cone packages write into one object directory (work/cone_lib): Lean resolves a module by
    the first search-path entry holding the root directory, so a namespace root (fwd8, iff, ...)
    spread over several package libs is not resolvable. Packages keep their own src and logs."""
    shared = pkg.parent / "cone_lib"
    shared.mkdir(parents=True, exist_ok=True)
    lib = pkg / "lib"
    if lib.is_symlink():
        return
    if lib.is_dir():
        def link_new(s: str, d: str) -> None:
            if not os.path.exists(d):  # a stale duplicate of an earlier phase is dropped
                os.link(s, d)
        shutil.copytree(lib, shared, dirs_exist_ok=True, copy_function=link_new)
        shutil.rmtree(lib)
    lib.symlink_to(shared)


def env_path(name: str) -> Path:
    val = os.environ.get(name)
    if not val:
        raise SystemExit(f"Missing required environment variable: {name}")
    return Path(val).resolve()


REPO_LINEAGE_DIRS = {"compose", "compose5", "compose6", "funds11", "funds12", "couple12"}

TIGHTENED_MAIN_OVERLAYS: dict[str, Path] = {
    "Prover4Base": V2 / "prover-refine5" / "Prover4Base.lean",
    "BlockDomainRefine": V2 / "prover-refine5" / "BlockDomainRefine.lean",
    "CommitC1C2Refine": V2 / "prover-refine5" / "CommitC1C2Refine.lean",
    "CommitFoldedAndOpenRefine": V2 / "prover-refine5" / "CommitFoldedAndOpenRefine.lean",
    "OpeningAndFoldRefine": V2 / "prover-refine5" / "OpeningAndFoldRefine.lean",
    "Contracts7": V2 / "prover7" / "Contracts7.lean",
}

# ARITH hand-written modules needed for `ArithDecision` and `OrderedBound15`
# (UNIFY10: includes `ArithPoolOuter`, `ArithPoolRollback`, `ArithBound`, built on join10).
ARITH_HANDWRITTEN = [
    "ArithBalanced",
    "ArithCertMath",
    "ArithCertTrace",
    "ArithCommit",
    "ArithCommitLog",
    "ArithCommitMath",
    "ArithCommitOod",
    "ArithDecision",
    "ArithDraws",
    "ArithExactMasks",
    "ArithGates",
    "ArithGateSplit",
    "ArithGeneralise",
    "ArithGeomShim",
    "ArithLog",
    "ArithMaskBridge",
    "ArithMasks",
    "ArithMaskStream",
    "ArithModelBalance",
    "ArithNoise",
    "ArithOpening",
    "ArithOpeningLog",
    "ArithOpeningRows",
    "ArithPrefix",
    "ArithPublicBytes",
    "ArithPublish",
    "ArithReplay",
    "ArithReplayAlg",
    "ArithReplayQueries",
    "ArithReplaySem",
    "ArithSeparation",
    "ArithStage2",
    "ArithStdLib",
    # UNIFY10: pool rollback chain, built on join10 (unified Pool externals)
    "ArithPoolOuter",
    "ArithPoolRollback",
    "ArithBound",
]


def stage_arith_sources(arith_src: Path, funs_path: Path) -> list[str]:
    """Stage all payment-independent ARITH prover sources into `arith_src`."""
    arith_src.mkdir(parents=True, exist_ok=True)

    # 1. Geometry chain (reuses main_cone10's tightened Contracts7; keeps tightened Ops11)
    for rel in (
        "prover8/Contracts8.lean",
        "prover9/Contracts9.lean",
        "prover10/Boundary10.lean",
        "prover11/Contracts11.lean",
    ):
        src = V2 / rel
        (arith_src / src.name).write_text(src.read_text())

    l10 = (V2 / "prover10/Layout10.lean").read_text()
    assert "import Geometry9" in l10
    (arith_src / "Layout10.lean").write_text(l10.replace("import Geometry9", "import ArithGeomShim"))

    for name in (
        "Dedup11", "Basic11", "Sim11", "Cells11", "Any11", "Count11",
        "Columns11", "Ops11", "Sparse11", "Ends11", "Mark11", "Rows11",
    ):
        (arith_src / f"{name}.lean").write_text((V2 / f"prover11/{name}.lean").read_text())

    link_dir = arith_src / "AspisV2Prover"
    link_dir.mkdir(exist_ok=True)
    link_funs = link_dir / "Funs.lean"
    if link_funs.exists() or link_funs.is_symlink():
        link_funs.unlink()
    link_funs.symlink_to(funs_path.resolve())
    try:
        subprocess.run([sys.executable, "-B", str(V2 / "prover11/layout.py"), str(arith_src)], check=True)
        subprocess.run([sys.executable, "-B", str(V2 / "prover11/layout.py"), str(arith_src), "--check"], check=True)
    finally:
        link_funs.unlink()
        try:
            link_dir.rmdir()
        except OSError:
            pass

    # 2. Terminal chain (reuses main_cone10's Evaluation7)
    subprocess.run(
        [sys.executable, "-B", str(ARITH_DIR / "stage_terminal.py"), str(arith_src), str(funs_path)],
        check=True,
    )
    # Remove duplicate Evaluation7.lean so main_cone10's Evaluation7 is used unambiguously
    eval7 = arith_src / "Evaluation7.lean"
    if eval7.exists():
        eval7.unlink()

    # 3. Replay chain (18 Replay* modules)
    subprocess.run(
        [sys.executable, "-B", str(ARITH_DIR / "stage_replay.py"), str(arith_src), str(funs_path)],
        check=True,
    )
    subprocess.run(
        [sys.executable, "-B", str(ARITH_DIR / "stage_replay.py"), "--check", str(arith_src), str(funs_path)],
        check=True,
    )

    # 4. Permutation + OrderedCampaign15 + OrderedBound15
    def stage_one(source: str, old: str, new: str) -> None:
        path = V2 / (source + ".lean")
        code = path.read_text()
        assert code.count(old) == 1, f"{source}: {old}"
        (arith_src / path.name).write_text(code.replace(old, new))

    stage_one("coupling3/MaskRoute", "import Priv3.RunningPrivacy", "import Model12")
    stage_one("coupling3/MaskOrder", "import MaskRoute", "import MaskRoute")
    stage_one("coupling7/FieldOrder", "import Monitor7", "import Seed")
    stage_one("coupling7/FieldValues", "import FieldOrder", "import FieldOrder")
    for name in ("Campaign15", "Bound15"):
        code = (V2 / "coupling15" / f"{name}.lean").read_text()
        code = code.replace("import Campaign15", "import OrderedCampaign15")
        code = "import FieldValues\n" + code.replace("V2.Coupling.Fifteen", "V2.Coupling.Fifteen.Ordered")
        code = code.replace("traceOrder", "R3.FieldOrder.layout")
        (arith_src / f"Ordered{name}.lean").write_text(code)

    # 5. Hand-written ARITH modules (patching ArithGeneralise.lean for main_cone10's OraclePair generalization)
    for name in ARITH_HANDWRITTEN:
        txt = (ARITH_DIR / f"{name}.lean").read_text()
        if name == "ArithGeneralise":
            old_jf = """theorem Joint.fast {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : Joint inst hash O) : FastOracle O := h.2"""
            new_jf = """theorem Joint.fast {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : Joint inst hash O) : FastOracle O := h.2

theorem Joint.toSelf {H : Type} {inst : aspis_core.digest.Digest32 H} {hash : H}
    {O : Bytes → Block} (h : Joint inst hash O) : Joint inst hash O := h"""
            old_ren = """  let rename (n : Name) :=
    if n == old then ``Joint
    else if n == ``V2.ProverRefine4.SingleOracle.digest then ``Joint.digest
    else if n == ``V2.ProverRefine4.SingleOracle.fast then ``Joint.fast
    else if targets.contains n then Name.str `V2.Prover9.Checked n.getString!
    else n"""
            new_ren = """  let rename (n : Name) :=
    if n == old || n == ``V2.ProverRefine4.OraclePair then ``Joint
    else if n == ``V2.ProverRefine4.SingleOracle.digest || n == ``V2.ProverRefine4.OraclePair.digest then ``Joint.digest
    else if n == ``V2.ProverRefine4.SingleOracle.fast || n == ``V2.ProverRefine4.OraclePair.fast then ``Joint.fast
    else if n == ``V2.ProverRefine4.SingleOracle.toOraclePair then ``Joint.toSelf
    else if targets.contains n then Name.str `V2.Prover9.Checked n.getString!
    else n"""
            assert txt.count(old_jf) == 1 and txt.count(old_ren) == 1
            txt = txt.replace(old_jf, new_jf, 1).replace(old_ren, new_ren, 1)
        (arith_src / f"{name}.lean").write_text(txt)

    return sorted(p.stem for p in arith_src.glob("*.lean"))


def main() -> None:
    dry_run = "--dry-run" in sys.argv[1:]
    stage_only = "--stage-only" in sys.argv[1:]
    work = Path.cwd().resolve()
    pin5 = env_path("PIN5_BASE")
    main_dir = env_path("MAIN")
    vref_dir = Path(os.environ.get("VREF", str(main_dir.parent / "vref"))).resolve()
    c15 = env_path("COUPLING15")
    if stage_only:
        base_lp_str = ""
        lean_bin = ""
        max_workers = 1
    else:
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
    # UNIFY10: PIN5_BASE/src carries pre-pin3 files that its own library excludes
    # (port5b/nolib-excluded.tsv, matched by sha256). They are not PIN5 modules of this build:
    # a same-named staged MAIN module, when present, replaces them.
    stale_pin5: set[str] = set()
    excl = Path(os.environ["V2"]) / "port5b" / "nolib-excluded.tsv"
    for row in excl.read_text().splitlines()[1:]:
        cols = row.split("\t")
        f = pin5 / "src" / cols[0]
        if f.is_file() and hashlib.sha256(f.read_bytes()).hexdigest() == cols[1]:
            stale_pin5.add(cols[0][:-5].replace("/", "."))
    # a PIN5 module that imports a stale one (transitively) is rebuilt from MAIN when MAIN has it
    im_names = set(load_imports(main_dir / "src"))
    grow = True
    while grow:
        grow = False
        for m, imps in ip.items():
            if m not in stale_pin5 and m in im_names and imps & stale_pin5:
                stale_pin5.add(m)
                grow = True
    ip = {m: v for m, v in ip.items() if m not in stale_pin5}
    iv = load_imports(vref_dir / "src")
    im = load_imports(main_dir / "src")
    # COUPLE12 modules are repository sources with no staged MAIN counterpart
    # and the repository files override the staged MAIN snapshot for the compose/funds lineage, so the
    # import graph is that of the sources actually compiled
    for ld in sorted(REPO_LINEAGE_DIRS):
        for cf in sorted((V2 / ld).glob("*.lean")):
            im[f"{ld}.{cf.stem}"] = set(
                re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)", cf.read_text(), re.M))
    ib = load_imports(c15 / "bal/src")
    ij = load_imports(c15 / "join/src")

    b12_files = {m for m in ib if m.startswith("B12")}

    def orig_to_b12(m: str) -> str | None:
        if m.startswith("Priv3.Priv."):
            tag = m[len("Priv3.Priv."):]
        elif m.startswith("Priv3."):
            tag = m[len("Priv3."):]
        else:
            return None
        cand = "B12" + tag.replace(".", "")
        return cand if cand in b12_files else None

    cloned = {m for m in (set(ip) | set(im)) if orig_to_b12(m) is not None}

    def remap_imports(imps: set[str]) -> set[str]:
        return {orig_to_b12(m) or m for m in imps}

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
    seeds = {
        "AspisV2.FunsExternal",
        "AspisV2Prover.TypesExternal",
        "AspisV2Prover.FunsExternal",
    }

    ip_r = {m: remap_imports(imps) for m, imps in ip.items() if m not in cloned}
    iv_r = {m: remap_imports(imps) for m, imps in iv.items()}
    im_r = {m: remap_imports(imps) for m, imps in im.items() if m not in cloned}
    # VREF modules (refine9 output, incl. the Online* shims) take precedence over the pre-pin3 MAIN files of the same name
    g_all = {**ip_r, **im_r, **iv_r, **ib, **ij}

    targets_all = [
        "Bound15", "Correspondence15", "Outer15",
        "compose.Compose", "compose.NonVacuity", "compose.AuditProbe",
        "compose.Experiment", "compose.Isolation",
        "AttemptComposeRefine", "Prover5End", "f10.Canonical",
        "Contracts7", "Evaluation7",
        # UNIFY10: the Pool-side modules now live in the same environment (unified externals)
        "compose.Linked", "compose.Withdrawal", "compose.Serial", "compose.Visible",
        "compose6.Withdrawal", "compose6.OtherCalls", "compose5.Withdrawal",
        "funds11.ComposedSoundness", "funds11.NonVacuity",
        # COUPLE12: funds12 redirect transport over the balanced simulator (interact12)
        "funds12.ComposedSoundness", "funds12.Step3Discharge", "funds12.Isolation",
    ]
    anc_all = ancestors(g_all, targets_all)

    above_b12 = cone_within(g_all, set(ib), anc_all) - set(ib)
    pin5_above_mods = sorted(m for m in (above_b12 - skip) if m in ip_r and m not in iv_r)

    g_below = {m: imps for m, imps in ip_r.items() if m not in above_b12 and m not in iv_r}
    anc_below = ancestors({**g_below, **ib}, [m for m in anc_all if m in g_below or m in ib])
    dirty_below = cone_within(g_below, seeds, anc_below & set(g_below))
    dirty_ns_below = {m.split(".")[0] for m in dirty_below if "." in m}
    reb_below = cone_within(
        g_below,
        dirty_below | {m for m in (anc_below & set(g_below)) if "." in m and m.split(".")[0] in dirty_ns_below},
        anc_below & set(g_below),
    )
    dirty_all_ext = cone_within(g_all, seeds, anc_all)
    dirty_ns_all = {m.split(".")[0] for m in dirty_all_ext if "." in m}
    reb_ext_all = cone_within(
        g_all,
        dirty_all_ext | {m for m in anc_all if "." in m and m.split(".")[0] in dirty_ns_all},
        anc_all,
    )
    pin5_below_mods = sorted(
        m for m in ((reb_below | (reb_ext_all & set(g_below))) - skip)
        if m in g_below and m not in ib and m not in ij
    )

    bal_mods = sorted(m for m in ib if m in anc_all)
    vref_mods = sorted(m for m in set(iv_r) - skip)

    # UNIFY10: PIN5_BASE modules that import a VREF module (e.g. OnlineLeaves imports TreeSuffix)
    # cannot be built before vref10; they and their PIN5 importers form pin5_vref10, built after it.
    # VREF modules that PIN5 modules below the B12 fork import (with their VREF ancestors) are
    # built inside pin5_below10 from the VREF sources, so no package layer is circular.
    early: set[str] = set()
    stack = [x for m in pin5_below_mods for x in g_all.get(m, set()) if x in iv_r and x not in skip]
    while stack:
        u = stack.pop()
        if u in early:
            continue
        early.add(u)
        stack.extend(x for x in g_all.get(u, set()) if x in iv_r and x not in skip and x not in early)
    assert not (early & set(ib)), "early VREF modules must not import the balanced hierarchy"
    vref_mods = [m for m in vref_mods if m not in early]
    vref_early_mods = sorted(early)
    vset = set(vref_mods)
    p5 = set(pin5_below_mods) | set(pin5_above_mods)
    moved = {m for m in p5 if g_all.get(m, set()) & vset}
    changed = True
    while changed:
        changed = False
        for m in p5 - moved:
            if g_all.get(m, set()) & moved:
                moved.add(m)
                changed = True
    pin5_vref_mods = sorted(moved)
    pin5_below_mods = [m for m in pin5_below_mods if m not in moved]
    pin5_above_mods = [m for m in pin5_above_mods if m not in moved]

    dirty_main = cone_within(g_all, seeds | set(vref_mods) | set(vref_early_mods) | set(bal_mods) | set(pin5_above_mods), anc_all)
    dirty_ns_main = {m.split(".")[0] for m in dirty_main if "." in m}
    reb_main = cone_within(
        g_all,
        dirty_main | {m for m in anc_all if "." in m and m.split(".")[0] in dirty_ns_main},
        anc_all,
    )
    reb_main |= {m for m in anc_all if m.startswith("couple12.")}  # COUPLE12 sources are always rebuilt in the cone
    main_mods = sorted(m for m in (reb_main - skip) if m in im_r and m not in ip_r and m not in iv_r)
    join_mods = sorted(m for m in ij if m in anc_all)
    # UNIFY10: MAIN-only modules that do not depend on the replaced externals are compiled
    # here from the staged MAIN sources (no read of MAIN/lib).
    # The pinned BCHLINK library (ArkLib, CompPoly, BCH.*, BCHLink.*) is read-only and is
    # compiled with its own options, so it is not rebuilt here.
    bch_root = Path(os.environ["BCHLINK_LIB"]).resolve()
    bch_have = {".".join(q.relative_to(bch_root).with_suffix("").parts) for q in bch_root.rglob("*.olean")}
    clean_main_mods = sorted(
        m for m in anc_all
        if m in im_r and m not in ip_r and m not in iv_r and m not in reb_main and m not in skip
        and m not in ij and m not in bch_have
    )

    print(
        f"Unified B12 cone sizes: pin5_below={len(pin5_below_mods)} bal={len(bal_mods)} "
        f"pin5_above={len(pin5_above_mods)} vref={len(vref_mods)} pin5_vref={len(pin5_vref_mods)} "
        f"main={len(main_mods)} join={len(join_mods)} clean_main={len(clean_main_mods)}",
        flush=True,
    )
    if dry_run:
        print("pin5_above:", pin5_above_mods)
        return

    above_rename: dict[str, str] = {
        "Priv3.Priv.P16.Binding": "B12P16Binding",
        "Priv3.Priv.P16.SimCore": "B12P16SimCore",
        "Priv3.Priv.P16.SimOracle": "B12P16SimOracle",
        "Priv3.Priv.P16.SimSound": "B12P16SimSound",
        "Priv3.Priv.P16.SimTape": "B12P16SimTape",
        "Priv3.Transfer": "B12Transfer",
        "Priv3.Simulation": "B12Simulation",
        "Priv3.Disclosure": "B12Disclosure",
        "Priv3.Reductions": "B12Reductions",
    }

    def rewrite_cloned_imports(text: str) -> str:
        def repl(match: re.Match[str]) -> str:
            prefix = match.group(1)
            mod = match.group(2)
            mapped = orig_to_b12(mod) or above_rename.get(mod)
            return f"{prefix}{mapped if mapped else mod}"
        return re.sub(r"^((?:public\s+)?import\s+)([A-Za-z0-9_.]+)", repl, text, flags=re.M)

    def run_pkg_compile(pkg: Path, pkg_name: str, out_mods: list[str], deps: dict[str, set[str]], lp_str: str) -> None:
        done: set[str] = set()
        # An existing object is reused only when its receipt carries the current source digest and no import
        # (in this package or in any search-path directory) has an object newer than it.  On an empty object
        # directory nothing exists, so a clean replay compiles everything.
        lib_dirs = [str(pkg / "lib")] + [x for x in lp_str.split(":") if x]
        def newest_import_mtime(src_text: str) -> float:
            best = 0.0
            for imp in re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.']+)", src_text, re.M):
                for d in lib_dirs:
                    o = Path(d) / (imp.replace(".", "/") + ".olean")
                    if o.exists():
                        best = max(best, o.stat().st_mtime)
                        break
            return best
        for om in out_mods:
            rel = om.replace(".", "/")
            o = pkg / "lib" / (rel + ".olean")
            tf = pkg / "logs" / (rel + ".time")
            if o.exists() and tf.exists():
                src_f = pkg / "src" / (rel + ".lean")
                cols = tf.read_text().strip().split("\t")
                if (len(cols) == 6 and cols[1] == "0" and cols[5] == hashlib.sha256(src_f.read_bytes()).hexdigest()
                        and newest_import_mtime(src_f.read_text(errors="ignore")) <= o.stat().st_mtime):
                    done.add(om)
        pending = set(out_mods) - done
        print(f"[{pkg_name}] total={len(out_mods)} already_done={len(done)} to_build={len(pending)}", flush=True)
        if not pending:
            return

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
                tail = (pkg / f"logs/{rel}.log").read_text(errors="ignore")[:2500]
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

    def build_pkg(
        pkg_name: str,
        mods: list[str],
        src_root_in: Path,
        lp_str: str,
        rewrite_b12: bool = False,
        patch_main: bool = False,
        rename_running: bool = False,
        rename_above: bool = False,
        extra_src: dict[str, Path] | None = None,
    ) -> None:
        pkg = work / pkg_name
        (pkg / "src").mkdir(parents=True, exist_ok=True)
        shared_lib(pkg)
        (pkg / "logs").mkdir(parents=True, exist_ok=True)
        (pkg / "lakefile.toml").write_text(f'name = "{pkg_name}"\n')
        b3_src = src_root_in.parent / "b3replay"
        b3_dst = pkg / "b3replay"
        if b3_src.is_dir() and not b3_dst.exists():
            shutil.copytree(b3_src, b3_dst)

        def out_mod(m: str) -> str:
            if rename_running and m == "Running":
                return "RunningC15"
            if rename_above and m in above_rename:
                return above_rename[m]
            return m

        out_mods = [out_mod(m) for m in mods]
        out_set = set(out_mods)
        for m in mods:
            om = out_mod(m)
            rel_in = m.replace(".", "/") + ".lean"
            rel_out = om.replace(".", "/") + ".lean"
            dst = pkg / "src" / rel_out
            dst.parent.mkdir(parents=True, exist_ok=True)
            if patch_main and m in TIGHTENED_MAIN_OVERLAYS:
                text = TIGHTENED_MAIN_OVERLAYS[m].read_text()
            elif patch_main and m.split(".")[0] in REPO_LINEAGE_DIRS and (V2 / rel_in).is_file():
                # UNIFY10: the compose/funds modules are repository sources; the staged MAIN copy
                # is the pre-unification snapshot, so the repository file is the one compiled
                text = (V2 / rel_in).read_text()
            else:
                text = ((extra_src or {}).get(m, src_root_in) / rel_in).read_text()
            if rewrite_b12:
                text = rewrite_cloned_imports(text)
            if patch_main:
                if m == "compose.Live":
                    assert "(Wire.interact " in text, "Wire.interact not found in compose.Live"
                    text = text.replace("(Wire.interact ", "(Wire.interact12 ", 1)
                elif m == "compose.Experiment":
                    text = cb9.patch_experiment_lean(text)
                elif m == "compose.Compose":
                    text = cb9.patch_compose_lean(text)
                elif m == "funds5.Handlers":
                    # V2-PIN-6: terminal_calls_exact skips the two expiry calls and the PaymentExpired branch
                    anchor = "  obtain ⟨master, lane⟩ := inputs\n  takeCall h withdrawal hw\n"
                    assert text.count(anchor) == 1, "funds5.Handlers expiry anchor"
                    text = text.replace(anchor, "  obtain ⟨master, lane⟩ := inputs\n"
                        "  takeCall h expirySlot hexpirySlot\n  takeCall h expiryWide hexpiryWide\n"
                        "  split at h\n  · takeCall h expiredError hexpiredError\n"
                        "    cases Result.ok_injective h\n  takeCall h withdrawal hw\n", 1)
                else:
                    text = cb9.patch_oracle_pair(m, text)
            if rename_running and re.search(r"^import Running\b", text, re.M):
                text = re.sub(r"^import Running\b", "import RunningC15", text, flags=re.M)
            if not dst.exists() or dst.read_text() != text:
                dst.write_text(text)
            (pkg / "lib" / rel_out).parent.mkdir(parents=True, exist_ok=True)
            (pkg / "logs" / rel_out).parent.mkdir(parents=True, exist_ok=True)

        # data files read by `include`-style elaboration (fwd8/Fixture8 reads its .bin beside the source)
        refine_dir = Path(os.environ["V2"]) / "refine"
        for binf in refine_dir.rglob("*.bin"):
            rel_bin = binf.relative_to(refine_dir)
            tgt = pkg / "src" / rel_bin
            if tgt.parent.is_dir() and (not tgt.exists() or tgt.read_bytes() != binf.read_bytes()):
                shutil.copyfile(binf, tgt)

        if stage_only:
            print(f"[{pkg_name}] staged {len(out_mods)} files", flush=True)
            return

        def pkg_deps(m: str) -> set[str]:
            # direct imports of the staged source, restricted to this package
            rel = out_mod(m).replace(".", "/")
            text = (pkg / "src" / (rel + ".lean")).read_text()
            imps = re.findall(r"^(?:public\s+)?import\s+([A-Za-z0-9_.']+)", text, re.M)
            return {x for x in imps if x in out_set}

        deps = {out_mod(m): pkg_deps(m) for m in mods}
        run_pkg_compile(pkg, pkg_name, out_mods, deps, lp_str)

    lp0 = f"{pin5}/lib:{base_lp_str}"
    build_pkg("main_clean10", clean_main_mods, main_dir / "src", lp0)

    lp1 = f"{work}/main_clean10/lib:{work}/ext10/lib:{pin5}/lib:{base_lp_str}"
    # Phase A: the pin5_below modules that the early VREF modules import; phase B: the early
    # VREF modules (vref10 owns every module of its namespace directories); phase C: the rest.
    early_set = set(vref_early_mods)
    need_a: set[str] = set()
    stack = [x for m in vref_early_mods for x in g_all.get(m, set()) if x in set(pin5_below_mods)]
    while stack:
        u = stack.pop()
        if u in need_a:
            continue
        need_a.add(u)
        stack.extend(x for x in g_all.get(u, set()) if x in set(pin5_below_mods) and x not in need_a)
    below_a = sorted(need_a)
    below_c = [m for m in pin5_below_mods if m not in need_a]
    build_pkg("pin5_below10", below_a, pin5 / "src", lp1)
    build_pkg("pin5_below10", vref_early_mods, vref_dir / "src", lp1, rewrite_b12=True)
    build_pkg("pin5_below10", below_c, pin5 / "src", lp1)

    lp2 = f"{work}/pin5_below10/lib:{lp1}"
    build_pkg("bal10", bal_mods, c15 / "bal/src", lp2)

    lp3 = f"{work}/bal10/lib:{lp2}"
    build_pkg("pin5_above10", pin5_above_mods, pin5 / "src", lp3, rewrite_b12=True, rename_above=True)

    lp4 = f"{work}/pin5_above10/lib:{lp3}"
    build_pkg("vref10", vref_mods, vref_dir / "src", lp4, rewrite_b12=True)

    lp4b = f"{work}/vref10/lib:{lp4}"
    build_pkg("pin5_vref10", pin5_vref_mods, pin5 / "src", lp4b, rewrite_b12=True, rename_above=True)

    lp5 = f"{work}/pin5_vref10/lib:{work}/vref10/lib:{work}/pin5_above10/lib:{work}/bal10/lib:{work}/pin5_below10/lib:{work}/ext10/lib:{work}/main_clean10/lib:{pin5}/lib:{base_lp_str}"
    build_pkg("main_cone10", main_mods, main_dir / "src", lp5, rewrite_b12=True, patch_main=True)

    lp6 = f"{work}/main_cone10/lib:{lp5}"
    build_pkg("join10", join_mods, c15 / "join/src", lp6, rename_running=True)

    # 7. Stage & build arith10 on top of join10 + main_cone10
    arith_pkg = work / "arith10"
    (arith_pkg / "src").mkdir(parents=True, exist_ok=True)
    shared_lib(arith_pkg)
    (arith_pkg / "logs").mkdir(parents=True, exist_ok=True)
    (arith_pkg / "lakefile.toml").write_text('name = "arith10"\n')
    arith_mods = stage_arith_sources(arith_pkg / "src", pin5 / "src/AspisV2Prover/Funs.lean")
    if stage_only:
        print(f"[arith10] staged {len(arith_mods)} files", flush=True)
        return
    ia = load_imports(arith_pkg / "src")
    arith_set = set(arith_mods)
    arith_deps = {m: (ia.get(m, set()) & arith_set) for m in arith_mods}
    lp7 = f"{work}/join10/lib:{lp6}"
    run_pkg_compile(arith_pkg, "arith10", arith_mods, arith_deps, lp7)


if __name__ == "__main__":
    main()
