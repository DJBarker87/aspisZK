#!/usr/bin/env python3
"""Compute the soundness-lane Phase 1 closure, boundary edges, and unchanged module list."""
import collections
import csv
import hashlib
import json
import pathlib
import re
import subprocess
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "AeneasMeta", "Lake", "Cli",
}
REEMIT_PREFIXES = ("ProverAspis.", "AspisX1.", "AspisX2.", "AspisShared.", "WrapD.")
BASE_COMMIT = "61abe449c8f"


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


def main():
    sel_path = pathlib.Path("build/proofs/selection/SELECTION-PIN-NEXT.tsv")
    rows = {r["module"]: r for r in csv.DictReader(sel_path.open(encoding="utf-8"), delimiter="\t")}
    deps = {m: parse_imports(pathlib.Path(r["tip_path"])) for m, r in rows.items()}

    # 1. Compute transitive dependency on re-emitted packages
    dep_reemit_memo = {}

    def dep_reemit(m: str) -> bool:
        if m in dep_reemit_memo:
            return dep_reemit_memo[m]
        if is_reemit(m):
            dep_reemit_memo[m] = True
            return True
        dep_reemit_memo[m] = False
        res = any(dep_reemit(d) for d in deps.get(m, []))
        dep_reemit_memo[m] = res
        return res

    for m in rows:
        dep_reemit(m)

    # 2. Unchanged modules across SELECTION-PIN-NEXT.tsv
    unchanged = sorted(m for m in rows if not is_reemit(m) and not dep_reemit(m))

    # Verify byte-identical to origin/main (61abe449c8f) using git ls-tree + git hash-object
    git_tree = subprocess.check_output(
        ["git", "ls-tree", "-r", BASE_COMMIT], text=True
    )
    base_blobs = {}
    for line in git_tree.splitlines():
        meta, path = line.split("\t", 1)
        blob = meta.split()[2]
        base_blobs[path] = blob

    mismatched = []
    verified_unchanged = []
    for m in unchanged:
        tp = rows[m]["tip_path"]
        b = pathlib.Path(tp).read_bytes()
        # git blob sha1
        hdr = f"blob {len(b)}\0".encode("utf-8")
        cur_blob = hashlib.sha1(hdr + b).hexdigest()
        if base_blobs.get(tp) != cur_blob:
            mismatched.append((m, tp, base_blobs.get(tp), cur_blob))
        else:
            verified_unchanged.append(m)

    print(f"Unchanged modules in SELECTION-PIN-NEXT: {len(unchanged)}")
    print(f"Byte-identical to {BASE_COMMIT}: {len(verified_unchanged)} (mismatched: {len(mismatched)})")
    if mismatched:
        print("MISMATCHED (first 10):", mismatched[:10])

    # 3. Phase 1 soundness scope
    def is_own(m: str) -> bool:
        r = rows[m]
        return r["rule"] == "sound-only" or (
            r["rule"] == "shared" and r["source_path"].startswith("proofs/soundness/")
        )

    p1_roots = sorted(m for m in rows if is_own(m))

    # Closure of Phase 1 roots
    closure = set()
    stack = list(p1_roots)
    while stack:
        m = stack.pop()
        if m in closure:
            continue
        closure.add(m)
        for d in deps.get(m, []):
            if d not in closure:
                stack.append(d)

    # Check if an own module depends transitively on any non-own reemit-dependent module
    dep_other_memo = {}

    def dep_other(m: str):
        if m in dep_other_memo:
            return dep_other_memo[m]
        if is_reemit(m) or not dep_reemit(m):
            dep_other_memo[m] = None
            return None
        if not is_own(m):
            dep_other_memo[m] = m
            return m
        dep_other_memo[m] = None
        for d in deps.get(m, []):
            res = dep_other(d)
            if res is not None:
                dep_other_memo[m] = res
                return res
        return None

    # Classify every module in closure
    mod_class = {}
    boundary_edges = []
    for m in sorted(closure):
        if is_reemit(m):
            mod_class[m] = "reemit"
        elif not dep_reemit(m):
            mod_class[m] = "unchanged"
        elif not is_own(m):
            mod_class[m] = "other_lane"
        else:
            blocker = dep_other(m)
            if blocker is None:
                mod_class[m] = "own_free"
            else:
                mod_class[m] = "own_blocked"
                for d in deps[m]:
                    if dep_reemit(d) and not is_reemit(d) and not is_own(d):
                        boundary_edges.append({
                            "from": m,
                            "from_rule": rows[m]["rule"],
                            "to": d,
                            "to_rule": rows[d]["rule"],
                            "to_source_path": rows[d]["source_path"],
                        })

    # Topological order & layers for own_free
    own_free_set = {m for m, c in mod_class.items() if c == "own_free"}
    order = []
    visited = set()

    def dfs(m):
        if m in visited:
            return
        visited.add(m)
        for d in deps[m]:
            if d in own_free_set:
                dfs(d)
        order.append(m)

    for m in sorted(own_free_set):
        dfs(m)

    layer = {}
    for m in order:
        dep_layers = [layer[d] for d in deps[m] if d in own_free_set]
        layer[m] = (max(dep_layers) + 1) if dep_layers else 0

    out_dir = pathlib.Path("tools/pnsound")
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "unchanged_modules.txt").write_text(
        "\n".join(verified_unchanged) + "\n", encoding="utf-8"
    )

    # Also write Phase 1 unchanged subset for comparison
    p1_unchanged = sorted(m for m in closure if mod_class[m] == "unchanged" and m in set(verified_unchanged))
    print(f"Phase 1 closure: {len(closure)}")
    counts = collections.Counter(mod_class.values())
    for k, v in sorted(counts.items()):
        print(f"  {k}: {v}")
    print(f"Phase 1 own_free layers: 0..{max(layer.values()) if layer else 0}")
    print(f"Direct boundary edges (own -> other_lane reemit): {len(boundary_edges)}")

    data = {
        "order": order,
        "layers": layer,
        "imports": {m: [d for d in deps[m] if d in own_free_set] for m in order},
        "all_imports": {m: deps[m] for m in order},
        "tip_paths": {m: rows[m]["tip_path"] for m in sorted(closure)},
        "rules": {m: rows[m]["rule"] for m in sorted(closure)},
        "class": mod_class,
        "boundary_edges": boundary_edges,
        "counts": dict(counts),
        "p1_unchanged_count": len(p1_unchanged),
        "total_verified_unchanged": len(verified_unchanged),
    }
    (out_dir / "pnsound_closure.json").write_text(
        json.dumps(data, indent=1) + "\n", encoding="utf-8"
    )

    # Build paths.txt
    base_lines = [
        l.strip()
        for l in pathlib.Path("tools/pinnext/base_paths.txt").read_text(encoding="utf-8").splitlines()
        if l.strip() and not l.strip().startswith("#")
    ]
    base_pin = [l for l in base_lines if l.startswith("project-offloads/codex-rust-next-fix-20261208/")]
    lib_roots = [l for l in base_lines if not l.startswith("project-offloads/codex-rust-next-fix-20261208/")]
    paths = (
        ["project-offloads/pn-sound-20261208/objects"]
        + base_pin
        + ["project-offloads/pn-sound-20261208/unchanged/objects"]
        + lib_roots
    )
    (out_dir / "paths.txt").write_text("\n".join(paths) + "\n", encoding="utf-8")
    print(f"Wrote tools/pnsound/paths.txt ({len(paths)} entries)")


if __name__ == "__main__":
    main()
