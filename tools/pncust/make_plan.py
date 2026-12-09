#!/usr/bin/env python3
"""Build the import closure, unchanged-module list, and staged source tarball for gm-pncust."""
import argparse
import collections
import csv
import hashlib
import json
import pathlib
import re
import subprocess
import tarfile

LIB = {
    "Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
    "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph",
    "LeanSearchClient", "Cli",
}
REEMIT = {"ProverAspis", "AspisX1", "AspisX2", "AspisShared", "WrapD"}
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.M,
)
EXTRA = {
    "AspisFormal.CircleFibreRoots": ["-DmaxRecDepth=20000"],
    "R0P.CircleSampler": ["-DmaxHeartbeats=1000000"],
}


def strip_comments(t: str) -> str:
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return re.sub(r"--[^\n]*", "", t)


def get_imports(path: pathlib.Path):
    text = path.read_text(encoding="utf-8", errors="replace")
    head = []
    for line in strip_comments(text).split("\n"):
        s = line.strip()
        if not s:
            continue
        if re.match(r"(?:public\s+|private\s+|meta\s+)*import\s", s) or s.startswith(("prelude", "module")):
            head.append(s)
            continue
        break
    return [i for i in IMPORT_RE.findall("\n".join(head)) if i.split(".")[0] not in LIB]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", required=True)
    ap.add_argument("--tar", help="Optional path to write src.tar.gz of all to-compile modules")
    args = ap.parse_args()

    root = pathlib.Path(".")
    out = pathlib.Path(args.out_dir)
    out.mkdir(parents=True, exist_ok=True)

    sel_rows = list(csv.DictReader(open(root / "build/proofs/selection/SELECTION-PIN-NEXT.tsv"), delimiter="\t"))
    sel = {r["module"]: r for r in sel_rows}
    aff_rows = list(csv.DictReader(open(root / "docs/privacy/rust-next-pin/AFFECTED-MODULES.tsv"), delimiter="\t"))
    aff = {r["module"]: r for r in aff_rows}

    scope_mods = sorted(r["module"] for r in sel_rows if r["rule"] in ("fund-v3", "completeness"))
    deps = {}
    closure = set()
    q = collections.deque(scope_mods)
    while q:
        m = q.popleft()
        if m in closure:
            continue
        closure.add(m)
        p = root / sel[m]["tip_path"]
        imps = get_imports(p) if p.is_file() else []
        deps[m] = sorted(set(imps))
        for d in deps[m]:
            if d not in closure:
                q.append(d)

    reaches = {}
    def check_reaches(m):
        if m in reaches:
            return reaches[m]
        reaches[m] = False
        if m.split(".")[0] in REEMIT:
            reaches[m] = True
            return True
        reaches[m] = any(check_reaches(d) for d in deps.get(m, []))
        return reaches[m]

    for m in closure:
        check_reaches(m)

    # Check byte-identity against origin/main for reaches=False modules
    diff_files = set(
        subprocess.check_output(["git", "diff", "--name-only", "origin/main", "HEAD"], text=True).splitlines()
    )

    unchanged = []
    emissions = []
    to_compile = []
    for m in sorted(closure):
        if m.split(".")[0] in REEMIT:
            emissions.append(m)
        elif not reaches[m] and sel[m]["tip_path"] not in diff_files:
            unchanged.append(m)
        else:
            to_compile.append(m)

    # Topological order & layers
    layer = {}
    def get_layer(m):
        if m in layer:
            return layer[m]
        ds = deps.get(m, [])
        layer[m] = 0 if not ds else 1 + max(get_layer(d) for d in ds)
        return layer[m]

    for m in closure:
        get_layer(m)

    order = sorted(to_compile, key=lambda m: (layer[m], m))
    rev = subprocess.check_output(["git", "rev-parse", "--short", "HEAD"], text=True).strip()

    # Check which in-scope lane(s) each module serves
    needed_by = {}
    for lane in ("fund-v3", "completeness"):
        lmods = [m for m in scope_mods if sel[m]["rule"] == lane]
        seen, st = set(), list(lmods)
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            st.extend(deps.get(x, []))
        needed_by[lane] = seen

    data = {
        "revision": rev,
        "scope_count": len(scope_mods),
        "closure_count": len(closure),
        "emission_count": len(emissions),
        "unchanged_count": len(unchanged),
        "to_compile_count": len(to_compile),
        "emissions": sorted(emissions),
        "unchanged": sorted(unchanged),
        "order": order,
        "imports": {m: deps[m] for m in to_compile},
        "rules": {m: sel[m]["rule"] for m in to_compile},
        "paths": {m: sel[m]["tip_path"] for m in to_compile},
        "layers": {m: layer[m] for m in to_compile},
        "affected": {m: aff[m]["status"] if m in aff else "unaffected" for m in to_compile},
        "in_fund_v3_closure": sorted(m for m in to_compile if m in needed_by["fund-v3"]),
        "in_completeness_closure": sorted(m for m in to_compile if m in needed_by["completeness"]),
        "extra": {m: EXTRA[m] for m in to_compile if m in EXTRA},
    }
    (out / "closure.json").write_text(json.dumps(data, indent=1) + "\n")
    (out / "unchanged.txt").write_text("\n".join(unchanged) + "\n")

    # Build paths.txt
    base_lines = [
        l.strip()
        for l in (root / "tools/pinnext/base_paths.txt").read_text().splitlines()
        if l.strip() and not l.strip().startswith("#")
    ]
    paths_lines = (
        [
            "project-offloads/pn-custody-20261208/objects",
            "project-offloads/pn-sound-20261208/objects",
        ]
        + base_lines[:4]
        + ["project-offloads/pn-custody-20261208/unchanged/objects"]
        + base_lines[4:]
    )
    (out / "paths.txt").write_text("\n".join(paths_lines) + "\n")

    if args.tar:
        with tarfile.open(args.tar, "w:gz") as tf:
            for m in to_compile:
                src_p = root / sel[m]["tip_path"]
                arc = "src/" + m.replace(".", "/") + ".lean"
                tf.add(src_p, arcname=arc)
        print(f"Wrote tarball {args.tar} ({len(to_compile)} files)")

    print(
        f"Plan ready: closure={len(closure)} emissions={len(emissions)} "
        f"unchanged={len(unchanged)} to_compile={len(to_compile)} "
        f"(fund_v3_cone={len(data['in_fund_v3_closure'])}, comp_cone={len(data['in_completeness_closure'])})"
    )


if __name__ == "__main__":
    main()
