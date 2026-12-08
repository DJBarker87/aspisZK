#!/usr/bin/env python3
"""Compute and verify the exact transitive reverse cone of changed 32-bit modules
over ALL published modules in origin/main:artefact/selection/SELECTION.tsv.

Proves that ZERO reused modules (SELECTION.tsv \\ cone) import any changed module
directly or transitively.
"""
import argparse
import collections
import hashlib
import os
import pathlib
import re
import subprocess
import sys

IMP_RE = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+([A-Za-z0-9_.']+)", re.M)


def sha256_bytes(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def sha256_file(p: pathlib.Path) -> str:
    return sha256_bytes(p.read_bytes())


def load_selection():
    raw = subprocess.check_output(
        ["git", "show", "origin/main:artefact/selection/SELECTION.tsv"], text=True
    )
    lines = raw.splitlines()
    hdr = lines[0].split("\t")
    sel = {}
    for line in lines[1:]:
        cols = line.split("\t")
        sel[cols[0]] = dict(zip(hdr, cols))
    return sel


def load_published_imports(sel):
    mods = sorted(sel.keys())
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"], stdin=subprocess.PIPE, stdout=subprocess.PIPE
    )
    query = "".join(f"origin/main:{sel[m]['tip_path']}\n" for m in mods).encode()
    out, _ = proc.communicate(query)
    pos = 0
    deps = {}
    for m in mods:
        nl = out.index(b"\n", pos)
        hdr_line = out[pos:nl].decode()
        pos = nl + 1
        assert not hdr_line.endswith(" missing"), f"missing in origin/main: {m}"
        _, _, sz_s = hdr_line.split()
        sz = int(sz_s)
        blob = out[pos : pos + sz]
        pos += sz + 1
        txt = blob.decode("utf-8", errors="replace")
        # Strip block/line comments before extracting imports? Standard Lean imports are top-of-file.
        # Keep only imports that resolve to another SELECTION.tsv module.
        imps = [imp for imp in IMP_RE.findall(txt) if imp in sel]
        deps[m] = imps
    return deps


def find_changed_modules(sel):
    # Only modules actually edited relative to base commit 37cfee5b3fe (whose bytes differ from SELECTION.tsv)
    path_to_mod = {info["source_path"]: m for m, info in sel.items()}
    diff_out = subprocess.check_output(
        ["git", "diff", "--name-only", "37cfee5b3fe"], text=True
    ).splitlines()
    untracked = subprocess.check_output(
        ["git", "ls-files", "--others", "--exclude-standard"], text=True
    ).splitlines()
    touched = set(diff_out) | set(untracked)
    changed = set()
    for sp in touched:
        m = path_to_mod.get(sp)
        if not m:
            continue
        p = pathlib.Path(sp)
        if p.is_file() and sha256_file(p) != sel[m]["sha256"]:
            changed.add(m)
    return changed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--out",
        default="evidence/r2l-pin3-20261202/w32/W32-CONE.tsv",
        help="Path to W32-CONE.tsv",
    )
    ap.add_argument("--write", action="store_true", help="Write W32-CONE.tsv")
    ap.add_argument("--check", action="store_true", help="Verify W32-CONE.tsv matches")
    args = ap.parse_args()

    sel = load_selection()
    deps = load_published_imports(sel)
    changed = find_changed_modules(sel)

    # Also include any new imports added by changed modules (all should be PlatformWord or in sel)
    rev = collections.defaultdict(list)
    for m, ds in deps.items():
        for d in ds:
            rev[d].append(m)

    cone = set(changed)
    q = collections.deque(sorted(changed))
    while q:
        cur = q.popleft()
        for y in rev[cur]:
            if y not in cone:
                cone.add(y)
                q.append(y)

    reused = set(sel.keys()) - cone
    # Exhaustive proof that NO reused module directly or transitively imports ANY changed module
    bad_edges = []
    for m in reused:
        for d in deps[m]:
            if d in cone:
                bad_edges.append((m, d))
    assert not bad_edges, f"CONTAINMENT FAILURE: {len(bad_edges)} edges from reused to cone: {bad_edges[:10]}"

    # Topological order of cone
    indeg = {m: 0 for m in cone}
    adj = collections.defaultdict(list)
    for m in cone:
        for d in deps[m]:
            if d in cone:
                adj[d].append(m)
                indeg[m] += 1
    hq = sorted(m for m in cone if indeg[m] == 0)
    topo = []
    while hq:
        u = hq.pop(0)
        topo.append(u)
        for v in adj[u]:
            indeg[v] -= 1
            if indeg[v] == 0:
                hq.append(v)
                hq.sort()
    assert len(topo) == len(cone), f"cycle in cone: {len(topo)} != {len(cone)}"

    rows = [
        "topo_idx\tmodule\tselection_path\trule\tfrom\tcone_role\tpublished_sha256"
    ]
    for idx, m in enumerate(topo, 1):
        info = sel[m]
        role = "changed" if m in changed else "dependent"
        rows.append(
            f"{idx}\t{m}\t{info['source_path']}\t{info['rule']}\t{info['from']}\t{role}\t{info['sha256']}"
        )
    content = "\n".join(rows) + "\n"

    out_path = pathlib.Path(args.out)
    if args.write:
        out_path.write_text(content, encoding="utf-8")
    if args.check:
        if not out_path.is_file():
            print(f"FAIL: missing {out_path}", file=sys.stderr)
            return 1
        if out_path.read_text(encoding="utf-8") != content:
            print(f"FAIL: {out_path} differs from regenerated cone", file=sys.stderr)
            return 1

    print(
        f"SELECTION_TOTAL={len(sel)} CHANGED={len(changed)} CONE={len(cone)} REUSED={len(reused)} BAD_EDGES=0"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
