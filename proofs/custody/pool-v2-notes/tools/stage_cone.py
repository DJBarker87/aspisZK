#!/usr/bin/env python3
"""Stage the exact AspisX2 transitive cone source tree for the v2-notes Pool proofs.

Builds a flat module-layout source directory containing:
  1. New AspisX2 emission (`proofs/extracted/pool-v2-notes/src/AspisX2/*.lean`);
  2. New/restated carrier and audit modules (`proofs/custody/pool-v2-notes/lean/*.lean`);
  3. Every remaining module in `build/proofs/selection/SELECTION.tsv` that transitively
     imports `AspisX2.*` (unchanged sources from this commit).

Modules that provably do NOT transitively import `AspisX2.*` are intentionally excluded
from the staged source directory so `lane_run.py` resolves them from the published pin3
object root (`replay-pin3-20261202/objects`).
"""
import argparse
import collections
import hashlib
import os
import pathlib
import re
import shutil
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "Lake",
}


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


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


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", default=".", help="Repository root")
    ap.add_argument("--out", required=True, help="Output staged source directory")
    ap.add_argument("--manifest-out", default="", help="Optional TSV listing staged module -> source path & sha256")
    args = ap.parse_args()

    repo = pathlib.Path(args.repo).resolve()
    out_dir = pathlib.Path(args.out).resolve()

    # 1. Load SELECTION.tsv
    sel_lines = (repo / "build/proofs/selection/SELECTION.tsv").read_text(encoding="utf-8").splitlines()[1:]
    sel_map = {}
    for line in sel_lines:
        if not line.strip():
            continue
        cols = line.split("\t")
        sel_map[cols[0]] = repo / cols[6]

    # 2. Load new AspisX2 emission overrides
    ax2_overrides = {}
    ax2_dir = repo / "proofs/extracted/pool-v2-notes/src"
    for p in sorted(ax2_dir.rglob("*.lean")):
        mod = ".".join(p.relative_to(ax2_dir).with_suffix("").parts)
        ax2_overrides[mod] = p

    # 3. Load new/edited v2 carrier & audit modules
    v2_overrides = {}
    v2_dir = repo / "proofs/custody/pool-v2-notes/lean"
    for p in sorted(v2_dir.rglob("*.lean")):
        mod = ".".join(p.relative_to(v2_dir).with_suffix("").parts)
        v2_overrides[mod] = p

    # Combined module -> effective source path map
    eff = dict(sel_map)
    eff.update(ax2_overrides)
    eff.update(v2_overrides)

    # Parse imports for every module in eff
    deps = {m: parse_imports(p) for m, p in eff.items()}
    rdeps = collections.defaultdict(list)
    for m, ds in deps.items():
        for d in ds:
            rdeps[d].append(m)

    # Transitive reverse cone of AspisX2.* plus all v2_overrides
    ax2_roots = [m for m in eff if m.startswith("AspisX2.")]
    cone = set(ax2_roots) | set(v2_overrides.keys())
    q = collections.deque(cone)
    while q:
        u = q.popleft()
        for v in rdeps.get(u, ()):
            if v not in cone:
                cone.add(v)
                q.append(v)

    # Verify NO module outside cone imports anything inside cone
    leaks = []
    for m in eff:
        if m in cone:
            continue
        for d in deps[m]:
            if d in cone:
                leaks.append((m, d))
    if leaks:
        print(f"ERROR: {len(leaks)} non-cone modules import cone modules: {leaks[:5]}", file=sys.stderr)
        return 1

    # Lean 4 findOLean resolves a nested package prefix (e.g. `contracts.*`) from the first
    # LEAN_PATH root that contains that directory. Include any non-cone modules sharing a nested
    # package prefix with the cone that are transitively imported by the cone (currently 12
    # emission-independent `contracts.*` modules) so `objects/contracts/` is complete.
    reused = set()
    q2 = collections.deque(cone)
    seen2 = set(cone)
    while q2:
        u = q2.popleft()
        for d in deps.get(u, ()):
            if d not in seen2:
                seen2.add(d)
                reused.add(d)
                q2.append(d)
    cone_nested_pkgs = {m.split(".")[0] for m in cone if "." in m}
    pkg_completion = {m for m in reused if "." in m and m.split(".")[0] in cone_nested_pkgs}
    staged_set = cone | pkg_completion

    if out_dir.exists():
        shutil.rmtree(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    rows = []
    for m in sorted(staged_set):
        src = eff[m]
        dst = out_dir / pathlib.Path(*m.split(".")).with_suffix(".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        try:
            os.link(src, dst)
        except OSError:
            shutil.copy2(src, dst)
        kind = (
            "new-emission"
            if m in ax2_overrides
            else (
                "v2-edited"
                if m in v2_overrides
                else ("pkg-completion" if m in pkg_completion else "carried-cone")
            )
        )
        rows.append((m, kind, str(src.relative_to(repo)), sha256_file(src)))

    if args.manifest_out:
        mp = pathlib.Path(args.manifest_out)
        mp.parent.mkdir(parents=True, exist_ok=True)
        with mp.open("w", encoding="utf-8") as f:
            f.write("module\tkind\trepo_path\tsha256\n")
            for r in rows:
                f.write("\t".join(r) + "\n")

    counts = collections.Counter(r[1] for r in rows)
    print(
        f"STAGED_CONE total={len(rows)} "
        f"new-emission={counts['new-emission']} "
        f"v2-edited={counts['v2-edited']} "
        f"carried-cone={counts['carried-cone']} "
        f"pkg-completion={counts['pkg-completion']} "
        f"leaks=0"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
