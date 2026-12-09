#!/usr/bin/env python3
"""Build the pn-privacy compile plan and unchanged-module list from SELECTION-PIN-NEXT.tsv."""
import argparse
import collections
import csv
import hashlib
import json
import pathlib
import re
import subprocess
import sys

LIB = {
    "Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq",
    "Lean", "Std", "Init", "ProofWidgets", "Plausible", "ImportGraph",
    "LeanSearchClient", "Cli",
}
EMIT_PREFIXES = {"ProverAspis", "AspisX1", "AspisX2", "AspisShared", "WrapD"}
IMPORT_RE = re.compile(
    r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)",
    re.M,
)
PRIV_RULES = {
    "privacy-only", "privacy-quick-only", "privacy-quick-override",
    "privacy-real-prover", "privacy-redirect-support", "prover-rust-chain",
}


def strip_comments(t: str) -> str:
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return re.sub(r"--[^\n]*", "", t)


def get_imports(p: pathlib.Path):
    text = p.read_text("utf-8", "replace")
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


def git_blob_sha(data: bytes) -> str:
    hdr = f"blob {len(data)}\0".encode("ascii")
    return hashlib.sha1(hdr + data).hexdigest()


def origin_main_blobs() -> dict:
    out = subprocess.check_output(
        ["git", "ls-tree", "-r", "origin/main"], text=True
    )
    res = {}
    for line in out.splitlines():
        meta, path = line.split("\t", 1)
        sha = meta.split()[2]
        res[path] = sha
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out-dir", required=True)
    args = ap.parse_args()
    out_dir = pathlib.Path(args.out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)

    sel = {
        r["module"]: r
        for r in csv.DictReader(
            open("build/proofs/selection/SELECTION-PIN-NEXT.tsv"), delimiter="\t"
        )
    }
    hl_quick = [
        r["module"]
        for r in csv.DictReader(
            open("build/proofs/selection/HEADLINES.tsv"), delimiter="\t"
        )
        if r.get("environment") == "quick"
    ]
    main_blobs = origin_main_blobs()

    deps = {}
    same_as_main = {}
    for m, r in sel.items():
        p = pathlib.Path(r["tip_path"])
        if not p.is_file():
            sys.exit(f"ERROR: missing source file {p} for {m}")
        data = p.read_bytes()
        deps[m] = get_imports(p)
        same_as_main[m] = (main_blobs.get(r["tip_path"]) == git_blob_sha(data))

    emit_memo = {}
    def is_emit_dep(m):
        if m in emit_memo:
            return emit_memo[m]
        emit_memo[m] = False
        if m.split(".")[0] in EMIT_PREFIXES:
            emit_memo[m] = True
            return True
        res = any(is_emit_dep(d) for d in deps.get(m, []))
        emit_memo[m] = res
        return res

    unchanged_memo = {}
    def is_unchanged(m):
        if m in unchanged_memo:
            return unchanged_memo[m]
        unchanged_memo[m] = False
        if m.split(".")[0] in EMIT_PREFIXES:
            return False
        if not same_as_main.get(m, False):
            return False
        res = all(is_unchanged(d) for d in deps.get(m, []))
        unchanged_memo[m] = res
        return res

    for m in sel:
        is_emit_dep(m)
        is_unchanged(m)

    shared_opr = {
        m for m, r in sel.items()
        if r["rule"] == "shared"
        and r["tip_path"].startswith("proofs/privacy/one-payment-relayer/")
        and is_emit_dep(m)
    }

    def closure(seeds):
        seen, st = set(), list(seeds)
        while st:
            x = st.pop()
            if x in seen:
                continue
            seen.add(x)
            st.extend(deps.get(x, []))
        return seen

    c_hl = closure(hl_quick)
    c_priv = closure({m for m, r in sel.items() if r["rule"] in PRIV_RULES} | shared_opr)
    c_comp = closure({m for m, r in sel.items() if r["rule"] == "completeness-link"})
    c_all = c_priv | c_comp

    # Topological order of c_all
    indeg = {m: 0 for m in c_all}
    rev = {m: [] for m in c_all}
    for m in c_all:
        for d in set(deps.get(m, [])):
            if d in c_all:
                indeg[m] += 1
                rev[d].append(m)
    q = collections.deque(sorted(m for m in c_all if indeg[m] == 0))
    order = []
    while q:
        m = q.popleft()
        order.append(m)
        for x in rev[m]:
            indeg[x] -= 1
            if indeg[x] == 0:
                q.append(x)
    if len(order) != len(c_all):
        sys.exit("ERROR: cycle in import graph")

    # Compute layer (distance from base/unchanged)
    layer = {}
    for m in order:
        if m.split(".")[0] in EMIT_PREFIXES or is_unchanged(m):
            layer[m] = 0
        else:
            layer[m] = 1 + max((layer.get(d, 0) for d in deps.get(m, [])), default=0)

    unchanged_list = sorted(m for m in c_all if is_unchanged(m))
    base_list = sorted(m for m in c_all if m.split(".")[0] in EMIT_PREFIXES)
    build_order = [m for m in order if not is_unchanged(m) and m.split(".")[0] not in EMIT_PREFIXES]

    def in_scope_for_edit(m):
        r = sel[m]["rule"]
        if r in PRIV_RULES or r in ("completeness-link", "completeness"):
            return True
        if m in shared_opr:
            return True
        return False

    plan = {
        "unchanged_count": len(unchanged_list),
        "base_count": len(base_list),
        "build_count": len(build_order),
        "hl_build_count": sum(1 for m in build_order if m in c_hl),
        "priv_build_count": sum(1 for m in build_order if m in c_priv),
        "comp_extra_build_count": sum(1 for m in build_order if m not in c_priv and m in c_comp),
        "order": build_order,
        "modules": {
            m: {
                "rule": sel[m]["rule"],
                "tip_path": sel[m]["tip_path"],
                "deps": sorted(set(deps[m])),
                "in_scope": in_scope_for_edit(m),
                "in_hl": m in c_hl,
                "in_priv": m in c_priv,
                "in_comp": m in c_comp,
                "layer": layer[m],
            }
            for m in build_order
        },
        "unchanged": unchanged_list,
        "base": base_list,
    }

    (out_dir / "unchanged_modules.txt").write_text("\n".join(unchanged_list) + "\n")
    (out_dir / "pn_privacy_plan.json").write_text(json.dumps(plan, indent=1) + "\n")

    print(f"Total closure: {len(c_all)}")
    print(f"  base (sealed): {len(base_list)}")
    print(f"  unchanged (byte-identical to origin/main, emit-indep): {len(unchanged_list)}")
    print(f"  to compile: {len(build_order)} (hl={plan['hl_build_count']}, priv={plan['priv_build_count']}, comp_extra={plan['comp_extra_build_count']})")
    in_sc = sum(1 for m in build_order if in_scope_for_edit(m))
    out_sc = len(build_order) - in_sc
    print(f"  in_scope (editable): {in_sc}, out_of_scope (compile-only, stop if fails): {out_sc}")


if __name__ == "__main__":
    main()
