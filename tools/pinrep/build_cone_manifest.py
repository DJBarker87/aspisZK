#!/usr/bin/env python3
"""Build lane_run.py manifests and cone file lists for gm-pinrep (default & quick)."""
import argparse
import csv
import json
import pathlib
import re
import subprocess
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "Lake",
}


def read_tsv(path: pathlib.Path):
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def parse_imports(path: pathlib.Path):
    out, depth = [], 0
    for line in path.read_text(encoding="utf-8", errors="replace").splitlines():
        t = line.strip()
        if depth or t.startswith("/-"):
            depth = max(0, depth + t.count("/-") - t.count("-/"))
            continue
        if not t or t.startswith("--") or t in ("module", "prelude"):
            continue
        m = re.match(r"(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(\S+)", t)
        if not m:
            break
        if m.group(1).split(".")[0] not in EXT_PREFIXES:
            out.append(m.group(1))
    return out


def search_root_for(mod: str, tip_path: str) -> str:
    p = pathlib.Path(tip_path)
    for _ in mod.split("."):
        p = p.parent
    return str(p)


def build_maps(repo: pathlib.Path, mode: str):
    sel = read_tsv(repo / "build/proofs/selection/SELECTION.tsv")
    delta = read_tsv(repo / "build/proofs/selection/SELECTION-RELEASE-DELTA.tsv")
    pinchg = read_tsv(repo / "build/proofs/selection/SELECTION-PINSTEP-CHANGES.tsv")
    mp = {r["module"]: r["tip_path"] for r in sel}
    for r in delta:
        mp[r["module"]] = r["tip_path"]
    for r in pinchg:
        mp[r["module"]] = r["tip_path"]
    if mode == "quick":
        quick = read_tsv(repo / "build/proofs/selection/SELECTION-QUICK.tsv")
        rsup = read_tsv(repo / "build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv")
        for r in quick:
            mp[r["module"]] = r["tip_path"]
        for r in rsup:
            mp[r["module"]] = r["tip_path"]
    return mp


def compute_cone(repo: pathlib.Path, mp: dict, lower_mods: set, roots: list):
    deps = {m: parse_imports(repo / p) for m, p in mp.items()}
    memo_pa = {}

    def in_pa(m):
        if m in memo_pa:
            return memo_pa[m]
        if m.startswith("ProverAspis."):
            memo_pa[m] = True
            return True
        memo_pa[m] = False
        res = any(in_pa(d) for d in deps.get(m, ()) if d in mp or d.startswith("ProverAspis."))
        memo_pa[m] = res
        return res

    # Closure of roots
    cl = set()
    stack = list(roots)
    while stack:
        x = stack.pop()
        if x in cl:
            continue
        cl.add(x)
        for d in deps.get(x, ()):
            if d in mp:
                stack.append(d)

    pa_in_cl = {m for m in cl if in_pa(m)}
    non_pa_new = {m for m in cl if m not in pa_in_cl and m not in lower_mods}
    compile_set = pa_in_cl | non_pa_new
    # Also ensure every dependency of a non_pa_new that is itself not in lower_mods is included (already in cl)
    return cl, pa_in_cl, non_pa_new, compile_set, deps


def git_rev(repo: pathlib.Path) -> str:
    try:
        return subprocess.check_output(
            ["git", "rev-parse", "--short=11", "HEAD"], cwd=repo, text=True
        ).strip()
    except Exception:
        return "unknown"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".")
    ap.add_argument("--mode", choices=["default", "quick"], required=True)
    ap.add_argument("--lower-mods", required=True)
    ap.add_argument("--roots", nargs="*", help="Explicit roots; if omitted, uses full cone roots for mode")
    ap.add_argument("--job", required=True)
    ap.add_argument("--manifest-out", required=True)
    ap.add_argument("--files-out", help="Optional output file listing relative .lean paths for staging cone")
    ap.add_argument("--all-pa", action="store_true", help="Include ALL ProverAspis-cone modules in mode (not only headline closure)")
    args = ap.parse_args()

    repo = pathlib.Path(args.repo).resolve()
    mp = build_maps(repo, args.mode)
    lower_mods = set(
        line.strip()
        for line in pathlib.Path(args.lower_mods).read_text(encoding="utf-8").splitlines()
        if line.strip()
    )

    if args.roots:
        roots = list(args.roots)
    elif args.mode == "default":
        hl = read_tsv(repo / "build/proofs/selection/HEADLINES.tsv")
        roots = sorted({r["module"] for r in hl if r["environment"] == "default"})
        if args.all_pa:
            # Add all PA-cone modules in default map
            deps_all = {m: parse_imports(repo / p) for m, p in mp.items()}
            memo = {}
            def f(m):
                if m in memo: return memo[m]
                if m.startswith("ProverAspis."): memo[m] = True; return True
                memo[m] = False
                r = any(f(d) for d in deps_all.get(m, ()) if d in mp or d.startswith("ProverAspis."))
                memo[m] = r
                return r
            all_pa_mods = sorted(m for m in mp if f(m))
            # Also add all SELECTION-RELEASE-DELTA modules
            delta = read_tsv(repo / "build/proofs/selection/SELECTION-RELEASE-DELTA.tsv")
            roots = sorted(set(roots) | set(all_pa_mods) | {r["module"] for r in delta})
    else:
        hl = read_tsv(repo / "build/proofs/selection/HEADLINES.tsv")
        rsup = read_tsv(repo / "build/proofs/selection/SELECTION-QUICK-REDIRECT-SUPPORT.tsv")
        roots = sorted(
            {r["module"] for r in hl if r["environment"] == "quick"}
            | {r["module"] for r in rsup}
        )

    cl, pa_in_cl, non_pa_new, compile_set, _ = compute_cone(repo, mp, lower_mods, roots)
    # Keep only roots that are in compile_set (non-PA modules already in lower_mods are reused from sealed roots)
    roots = sorted(r for r in roots if r in compile_set)

    # Search dirs covering compile_set
    search_dirs = sorted({search_root_for(m, mp[m]) for m in compile_set})

    work_dir = (
        "project-offloads/codex-pv-pinrep-default-20261207"
        if args.mode == "default"
        else "project-offloads/codex-pv-pinrep-quick-20261207"
    )
    paths_file = (
        "tools/pinrep/default_paths.txt"
        if args.mode == "default"
        else "tools/pinrep/quick_paths.txt"
    )

    manifest = {
        "job": args.job,
        "format": "pin3",
        "source_revision": git_rev(repo),
        "source_root": ".",
        "search": search_dirs,
        "roots": roots,
        "paths_file": paths_file,
        "admission": "streamb-slots/turn.sh",
        "toolchain": "leanprover/lean4:v4.36.0-rc2",
        "memory_high": "6G",
        "memory_max": "8G",
        "memory_swap_max": "0",
        "lean_mem_mb": 7000,
        "time_limit_s": 600,
        "disk_floor_gib": 66,
        "work_dir": work_dir,
        "objects_dir": f"{work_dir}/objects",
        "receipts": [],
    }
    pathlib.Path(args.manifest_out).write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )

    if args.files_out:
        # Include all compile_set .lean files + paths_file + lane_run.py
        files = sorted({mp[m] for m in compile_set})
        pathlib.Path(args.files_out).write_text("\n".join(files) + "\n", encoding="utf-8")

    print(
        f"MODE={args.mode} ROOTS={len(roots)} CLOSURE={len(cl)} "
        f"COMPILE={len(compile_set)} (PA={len(pa_in_cl)} NON_PA_NEW={len(non_pa_new)}) "
        f"SEARCH_DIRS={len(search_dirs)}"
    )


if __name__ == "__main__":
    main()
