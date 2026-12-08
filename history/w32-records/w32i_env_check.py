#!/usr/bin/env python3
"""Environment verifier for gm-w32i (both default and quick single-version roots).

Runs on the build host; prints only relative root names and zero host identifiers.
- mode=default: proves pv-w32i-default-pin3-20261206 + pv-w32d + replay-pin3 is one
  single unmixed client-default environment (0 stale importers, ProverAspis.Funs =
  replay-pin3 sha 8736cb0c779b).
- mode=quick: proves pv-w32i-quick-pin3-20261206 + emission-independent objects from
  pv-w32d / replay-pin3 is one single unmixed client-quick environment:
  * ProverAspis.{TypesExternal,Types,FunsExternal,Funs} are loaded from own root;
  * EVERY module in the transitive closure that imports ProverAspis.* transitively is
    loaded from own root (0 client-default cone objects reused);
  * NO module loaded from pv-w32d or replay-pin3 transitively imports ProverAspis.*
    or any module in own root.
"""
import argparse
import collections
import hashlib
import json
import pathlib
import re
import sys

EXPECTED_DEFAULT_FUNS_SHA = (
    "8736cb0c779bf27b3026a1e6bf66e2952a06872974d4941318f0f1108f2f91a8"
)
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


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["default", "quick"], required=True)
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--src-base", required=True)
    ap.add_argument("--replay-plan", required=True)
    ap.add_argument("--w32d-src-base", default="")
    ap.add_argument("--w32d-sources-tsv", default="")
    args = ap.parse_args()

    base = pathlib.Path(args.paths_base).resolve()
    src_base = pathlib.Path(args.src_base).resolve()
    cfg = json.loads(pathlib.Path(args.manifest).read_text(encoding="utf-8"))
    search_dirs = [(src_base / d).resolve() for d in cfg["search"]]

    raw_roots = [
        line.strip()
        for line in pathlib.Path(args.paths_file).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]
    roots = [(rel, (base / rel).resolve()) for rel in raw_roots]
    own_rel, own_dir = roots[0]

    # Map all compiled objects in own_dir
    own_mods = {}
    for p in sorted(own_dir.rglob("*.olean")):
        rel = p.relative_to(own_dir).with_suffix("")
        mod = ".".join(rel.parts)
        own_mods[mod] = (p, sha256_file(p))

    # Map sources for own_mods via manifest search dirs
    def find_local_src(mod):
        rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        for d in search_dirs:
            cand = d / rel
            if cand.is_file():
                return cand
        return None

    # Also map pv-w32d sources if provided
    w32d_srcs = {}
    if args.w32d_src_base and args.w32d_sources_tsv:
        wb = pathlib.Path(args.w32d_src_base).resolve()
        with open(args.w32d_sources_tsv, encoding="utf-8") as f:
            f.readline()
            for line in f:
                if line.strip():
                    cols = line.rstrip("\n").split("\t")
                    p = wb / cols[1]
                    if p.is_file():
                        w32d_srcs[cols[0]] = p

    plan = json.loads(pathlib.Path(args.replay_plan).read_text(encoding="utf-8"))["modules"]

    def find_all_hits(mod):
        orel = pathlib.Path(*mod.split(".")).with_suffix(".olean")
        hits = []
        for r_rel, r_dir in roots:
            cand = r_dir / orel
            if cand.is_file():
                hits.append((r_rel, sha256_file(cand)))
        return hits

    # Walk full transitive closure of all own_mods
    loaded = {}
    deps = {}
    q = collections.deque(sorted(own_mods.keys()))
    seen = set(own_mods.keys())

    while q:
        m = q.popleft()
        if m in loaded:
            continue
        hits = find_all_hits(m)
        if not hits:
            continue
        r_rel, sha = hits[0]
        loaded[m] = (r_rel, sha, hits)
        if r_rel == own_rel:
            sp = find_local_src(m)
            imps = parse_imports(sp) if sp else (plan[m]["deps"] if m in plan else [])
        elif r_rel == "project-offloads/pv-w32d-pin3-20261206/objects" and m in w32d_srcs:
            imps = parse_imports(w32d_srcs[m])
        elif m in plan:
            imps = [d for d in plan[m]["deps"] if d.split(".")[0] not in EXT_PREFIXES]
        else:
            imps = []
        deps[m] = imps
        for d in imps:
            if d not in seen:
                seen.add(d)
                q.append(d)

    # Compute transitive reachability of ProverAspis.* over loaded graph
    memo_pa = {}
    def touches_pa(m, stack=None):
        if m in memo_pa:
            return memo_pa[m]
        if m.startswith("ProverAspis."):
            memo_pa[m] = True
            return True
        if stack is None:
            stack = set()
        if m in stack:
            return False
        stack.add(m)
        res = any(touches_pa(d, stack) for d in deps.get(m, ()) if d in loaded)
        stack.remove(m)
        memo_pa[m] = res
        return res

    for m in loaded:
        touches_pa(m)

    by_root = collections.Counter(r_rel for r_rel, _, _ in loaded.values())
    w32d_rel = "project-offloads/pv-w32d-pin3-20261206/objects"
    rep_rel = "project-offloads/replay-pin3-20261202/objects"

    # Check stale edges: a module in a lower root must NEVER import a module in a higher root
    root_rank = {rel: idx for idx, (rel, _) in enumerate(roots)}
    stale_edges = []
    for m, (r_rel, _, _) in loaded.items():
        rm = root_rank[r_rel]
        for d in deps.get(m, ()):
            if d in loaded:
                rd = root_rank[loaded[d][0]]
                if rd < rm:
                    stale_edges.append((m, r_rel, d, loaded[d][0]))

    print(f"MODE={args.mode} OWN_OBJECTS={len(own_mods)} TRANSITIVE_TOTAL={len(loaded)}")
    for r_rel, cnt in sorted(by_root.items()):
        print(f"  ROOT {r_rel}: {cnt}")
    print(f"STALE_CROSS_ROOT_EDGES={len(stale_edges)}")
    for e in stale_edges[:10]:
        print("  STALE:", e)

    if args.mode == "default":
        pf = loaded.get("ProverAspis.Funs")
        prover_ok = (
            pf is not None
            and pf[0] == rep_rel
            and pf[1] == EXPECTED_DEFAULT_FUNS_SHA
        )
        # Own objects must not overlap w32d or replay-pin3
        own_overlaps = [m for m in own_mods if len(loaded[m][2]) > 1]
        print(
            f"PROVER_ASPIS_FUNS_OK={prover_ok} "
            f"root={pf[0] if pf else 'MISSING'} sha={pf[1][:12] if pf else '-'}"
        )
        print(f"OWN_OVERLAPS_LOWER={len(own_overlaps)}")
        for m in own_overlaps[:10]:
            print("  OVERLAP:", m, loaded[m][2])
        ok = prover_ok and not stale_edges and not own_overlaps
        print("VERDICT=" + ("SINGLE_ENVIRONMENT_OK" if ok else "FAILED"))
        return 0 if ok else 1
    else:
        pa_mods = [
            "ProverAspis.TypesExternal",
            "ProverAspis.Types",
            "ProverAspis.FunsExternal",
            "ProverAspis.Funs",
        ]
        pa_ok = all(m in loaded and loaded[m][0] == own_rel for m in pa_mods)
        stale_cone = [
            (m, loaded[m][0])
            for m in loaded
            if memo_pa.get(m, False) and loaded[m][0] != own_rel
        ]
        reused_non_indep = [
            (m, loaded[m][0])
            for m in loaded
            if loaded[m][0] in (w32d_rel, rep_rel) and memo_pa.get(m, False)
        ]
        print(f"PROVER_ASPIS_ALL_IN_OWN_ROOT={pa_ok}")
        for pm in pa_mods:
            info = loaded.get(pm)
            print(f"  {pm}: root={info[0] if info else 'MISSING'} sha={info[1][:12] if info else '-'}")
        print(f"STALE_PROVER_CONE_OBJECTS={len(stale_cone)}")
        for x in stale_cone[:10]:
            print("  STALE_CONE:", x)
        print(f"REUSED_NON_EMISSION_INDEPENDENT={len(reused_non_indep)}")
        ok = pa_ok and not stale_edges and not stale_cone and not reused_non_indep
        print("VERDICT=" + ("SINGLE_ENVIRONMENT_QUICK_OK" if ok else "FAILED"))
        return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
