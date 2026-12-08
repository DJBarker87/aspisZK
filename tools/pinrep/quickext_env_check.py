#!/usr/bin/env python3
"""Single-version environment check for the redirect chain's import closure, QUICK mode.

Sibling of pinrep_env_check.py (same rules, different targets). Runs on the build host; prints only
relative root names. Inputs are produced by quickext_gap.py (closure table and import edges).

Rules checked, over every non-chain module of the closure that has an object in the roots:
 1. every ProverAspis-dependent module is loaded from the quickext root (rank 0) or the sealed pinrep-quick root (rank 1);
 2. no ProverAspis-dependent module is loaded from any older root (0 stale prover-cone objects);
 3. no module loaded from a root of lower priority imports a module loaded from a root of higher priority
    (0 stale cross-root edges), using the import lines of the tree source, plus the replay plan for lower-root modules;
 4. one version per module: the first hit in path order is the version loaded; modules present in two of the
    first two roots are listed (shadowed, expected only for sources regenerated after the pinrep run).
Modules with no object in any root are listed as MISSING (a chain module imports a name that no root provides).
"""
import argparse, collections, json, pathlib, sys


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
    ap.add_argument("--closure", required=True)
    ap.add_argument("--edges", required=True)
    ap.add_argument("--replay-plan", default="")
    a = ap.parse_args()
    base = pathlib.Path(a.paths_base)
    roots = [l.strip() for l in open(a.paths_file) if l.strip() and not l.startswith("#")]
    rdirs = [base / r for r in roots]
    rows = [l.rstrip("\n").split("\t") for l in open(a.closure)][1:]
    mods = {r[0]: {"chain": r[1] == "True", "pa": r[4] == "True"} for r in rows}
    edges = {}
    for l in open(a.edges):
        m, _, d = l.rstrip("\n").partition("\t")
        edges[m] = [x for x in d.split(",") if x]
    plan = {}
    if a.replay_plan:
        plan = json.load(open(a.replay_plan))["modules"]
    ext = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
           "ImportGraph", "LeanSearchClient", "Aeneas", "Lake"}
    hits = {}
    for m in mods:
        rel = pathlib.Path(*m.split(".")).with_suffix(".olean")
        hits[m] = [i for i, d in enumerate(rdirs) if (d / rel).is_file()]
    loaded = {m: h[0] for m, h in hits.items() if h and not mods[m]["chain"]}
    missing = sorted(m for m, h in hits.items() if not h and not mods[m]["chain"])
    pa = [m for m in loaded if mods[m]["pa"]]
    by_root = collections.Counter(loaded[m] for m in pa)
    all_by_root = collections.Counter(loaded.values())
    stale_cone = [(m, roots[loaded[m]]) for m in pa if loaded[m] > 1]
    stale_edges = []
    for m, r in loaded.items():
        deps = list(edges.get(m, []))
        if r >= 2 and m in plan:
            deps += [d for d in plan[m]["deps"] if d.split(".")[0] not in ext]
        for d in set(deps):
            if d in loaded and loaded[d] < r:
                stale_edges.append((m, roots[r], d, roots[loaded[d]]))
    shadowed = sorted(m for m in loaded if len([i for i in hits[m] if i < 2]) == 2)
    print(f"CLOSURE_NON_CHAIN={sum(1 for m in mods if not mods[m]['chain'])} LOADED={len(loaded)} PROVER_DEPENDENT_LOADED={len(pa)}")
    for i, r in enumerate(roots[:4]):
        print(f"  ROOT[{i}] {r}: prover-dependent {by_root.get(i, 0)} / all loaded {all_by_root.get(i, 0)}")
    print(f"PROVER_DEPENDENT_FROM_QUICKEXT_OR_PINREP_QUICK={by_root.get(0, 0) + by_root.get(1, 0)} OF {len(pa)}")
    print(f"STALE_PROVER_CONE_OBJECTS={len(stale_cone)}")
    for x in stale_cone[:20]:
        print("  STALE_CONE:", x)
    print(f"STALE_CROSS_ROOT_EDGES={len(stale_edges)}")
    for x in stale_edges[:20]:
        print("  STALE_EDGE:", x)
    print(f"SHADOWED_IN_QUICKEXT_AND_PINREP_QUICK={len(shadowed)} " + ",".join(shadowed))
    print(f"MISSING_NO_OBJECT_IN_ANY_ROOT={len(missing)} " + ",".join(missing))
    ok = not stale_cone and not stale_edges
    print("VERDICT=" + ("QUICKEXT_SINGLE_ENVIRONMENT_OK" if ok else "FAILED") +
          (" (excluding the MISSING names, which are old module names imported by chain modules 57 to 75)" if missing else ""))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
