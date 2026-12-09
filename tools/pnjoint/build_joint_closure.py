#!/usr/bin/env python3
"""Compute the joint uncompiled closure (sound-only, shared under proofs/soundness/,
fund-v3, and completeness model) for pn-joint-20261208.
"""
import argparse
import collections
import csv
import json
import pathlib
import re
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "AeneasMeta", "Lake", "Cli",
}
REEMIT_PREFIXES = ("ProverAspis.", "AspisX1.", "AspisX2.", "AspisShared.", "WrapD.")

DROPPED_CONTRACTS = {
    "contracts.CoreArraySliceOps_sliceArrayNe",
    "contracts.CoreArraySliceOps_arrayMap",
    "contracts.CoreArraySliceOps_poolSliceArrayNe",
    "contracts.CoreOptionResultCombinators_unwrapOrElse",
    "contracts.CoreOptionResultCombinators_poolDeposit10",
    "contracts.CoreOptionResultCombinators_poolIsOkAnd",
    "contracts.CoreOptionResultCombinators_poolOptionTry26",
    "contracts.CoreOptionResultCombinators_poolOptionU64Eq18",
    "contracts.CoreOptionResultCombinators_poolResultOk",
    "contracts.CoreOptionResultCombinators_poolThenSomeUsize24",
    "contracts.TrustedStd_rangeClone",
    "TrustedStd_rangeClone",
}

COMPLETENESS_MODEL_PREFIXES = (
    "proofs/completeness/model/",
    "proofs/completeness/g35/",
    "proofs/completeness/g36/",
    "proofs/completeness/g37/",
    "proofs/completeness/evidence/",
)


def is_reemit(mod: str) -> bool:
    return mod.startswith(REEMIT_PREFIXES)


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


def is_in_scope(row: dict) -> bool:
    rule = row["rule"]
    sp = row["source_path"]
    if rule == "sound-only":
        return True
    if rule == "shared" and sp.startswith("proofs/soundness/"):
        return True
    if rule == "fund-v3":
        return True
    if rule == "redirect-page-function":
        return True
    if rule in ("completeness", "completeness-link"):
        return sp.startswith(COMPLETENESS_MODEL_PREFIXES)
    return False


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seeded-file", default="tools/pnjoint/seeded_modules.txt")
    ap.add_argument("--out-json", default="tools/pnjoint/pnjoint_closure.json")
    args = ap.parse_args()

    sel_path = pathlib.Path("build/proofs/selection/SELECTION-PIN-NEXT.tsv")
    rows = {r["module"]: r for r in csv.DictReader(sel_path.open(encoding="utf-8"), delimiter="\t")}
    seeded = set(
        line.strip()
        for line in pathlib.Path(args.seeded_file).read_text(encoding="utf-8").splitlines()
        if line.strip()
    )
    deps = {m: parse_imports(pathlib.Path(r["tip_path"])) for m, r in rows.items()}

    in_scope = {m for m, r in rows.items() if is_in_scope(r) and m not in DROPPED_CONTRACTS}
    remaining = sorted(m for m in in_scope if m not in seeded)

    # Check if a module depends transitively on any unseeded out-of-scope module (excluding reemit & dropped contracts)
    blocker_memo = {}

    def find_blockers(m: str) -> set:
        if m in blocker_memo:
            return blocker_memo[m]
        if is_reemit(m) or m in seeded or m in DROPPED_CONTRACTS:
            blocker_memo[m] = set()
            return set()
        if m not in in_scope:
            blocker_memo[m] = {m}
            return {m}
        blocker_memo[m] = set()
        b = set()
        for d in deps.get(m, []):
            b |= find_blockers(d)
        blocker_memo[m] = b
        return b

    joint_free = []
    joint_blocked = []
    direct_boundary_edges = []
    dropped_importers = {}

    for m in remaining:
        d_dropped = [d for d in deps[m] if d in DROPPED_CONTRACTS]
        if d_dropped:
            dropped_importers[m] = d_dropped
        b = find_blockers(m)
        if not b:
            joint_free.append(m)
        else:
            joint_blocked.append(m)
            for d in deps[m]:
                if d not in seeded and not is_reemit(d) and d not in DROPPED_CONTRACTS and d not in in_scope:
                    r_d = rows.get(d, {})
                    direct_boundary_edges.append({
                        "from": m,
                        "from_rule": rows[m]["rule"],
                        "to": d,
                        "to_rule": r_d.get("rule", "UNKNOWN"),
                        "to_source_path": r_d.get("source_path", "UNKNOWN"),
                    })

    # Topological sort and layers for joint_free
    free_set = set(joint_free)
    order = []
    visited = set()

    def dfs(m):
        if m in visited:
            return
        visited.add(m)
        for d in deps[m]:
            if d in free_set:
                dfs(d)
        order.append(m)

    for m in sorted(free_set):
        dfs(m)

    layers = {}
    for m in order:
        dep_layers = [layers[d] for d in deps[m] if d in free_set]
        layers[m] = (max(dep_layers) + 1) if dep_layers else 0

    free_by_rule = collections.Counter(rows[m]["rule"] for m in joint_free)
    blocked_by_rule = collections.Counter(rows[m]["rule"] for m in joint_blocked)
    blocker_targets = collections.Counter(e["to"] for e in direct_boundary_edges)

    print(f"Total in-scope (excl. 12 dropped): {len(in_scope)}")
    print(f"Already seeded: {len(in_scope) - len(remaining)}")
    print(f"Remaining in-scope: {len(remaining)}")
    print(f"  joint_free (compilable now): {len(joint_free)} {dict(free_by_rule)}")
    print(f"  joint_blocked (on privacy/out-of-scope): {len(joint_blocked)} {dict(blocked_by_rule)}")
    print(f"  joint_free layers: 0..{max(layers.values()) if layers else 0}")
    print(f"  modules importing dropped contracts: {len(dropped_importers)}")
    for m, dd in sorted(dropped_importers.items()):
        print(f"    DROPPED_IMP {m} [{rows[m]['rule']}]: {dd}")
    print(f"  direct boundary edges: {len(direct_boundary_edges)} across {len(blocker_targets)} distinct targets")
    for tgt, cnt in sorted(blocker_targets.items()):
        r_t = rows.get(tgt, {})
        print(f"    BLOCKER {tgt} [{r_t.get('rule','?')}] ({r_t.get('source_path','?')}): {cnt} edge(s)")

    out = {
        "order": order,
        "layers": layers,
        "imports": {m: [d for d in deps[m] if d in free_set] for m in order},
        "all_imports": {m: deps[m] for m in remaining},
        "tip_paths": {m: rows[m]["tip_path"] for m in remaining},
        "rules": {m: rows[m]["rule"] for m in remaining},
        "source_paths": {m: rows[m]["source_path"] for m in remaining},
        "joint_free": joint_free,
        "joint_blocked": joint_blocked,
        "dropped_importers": dropped_importers,
        "direct_boundary_edges": direct_boundary_edges,
        "counts": {
            "in_scope_total": len(in_scope),
            "already_seeded": len(in_scope) - len(remaining),
            "remaining": len(remaining),
            "joint_free": len(joint_free),
            "joint_blocked": len(joint_blocked),
            "free_by_rule": dict(free_by_rule),
            "blocked_by_rule": dict(blocked_by_rule),
        },
    }
    pathlib.Path(args.out_json).write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    print(f"Wrote {args.out_json}")


if __name__ == "__main__":
    sys.exit(main())
