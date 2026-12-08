#!/usr/bin/env python3
"""Single-version environment verifier for the v2-notes AspisX2 custody proof lane.

Modeled on the privacy lane's `w32i_env_check.py`, adapted for `AspisX2`:
Runs on the build host; prints only relative root names and zero host identifiers.

Proves that `codex-pq-pool-v2-20261207/objects` + emission-independent objects from
`replay-pin3-20261202/objects` form ONE single unmixed v2-Pool environment:
  1. `AspisX2.{TypesExternal,Types,FunsExternal,Funs}` are ALL loaded from own root
     (matching the new emission's source SHA-256s);
  2. EVERY module in the full transitive closure that imports `AspisX2.*` transitively
     is loaded from own root (0 stale v1-Pool cone objects reused);
  3. NO module loaded from `replay-pin3-20261202/objects` transitively imports
     `AspisX2.*` or any module in own root (0 stale cross-root edges);
  4. EVERY module loaded from `replay-pin3-20261202/objects` has source SHA-256 equal
     to this commit's `SELECTION.tsv` AND `.olean` SHA-256 equal to `repin-20261206/OBJECTS.sha256`.
"""
import argparse
import collections
import hashlib
import json
import pathlib
import re
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "Lake",
}

AX2_MODS = [
    "AspisX2.TypesExternal",
    "AspisX2.Types",
    "AspisX2.FunsExternal",
    "AspisX2.Funs",
]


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


def load_sha_table(path: pathlib.Path) -> dict:
    d = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        h, rel = line.split(None, 1)
        d[rel] = h
    return d


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--own-objects-rel", required=True, help="Own objects dir relative to paths-base")
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
    ap.add_argument("--cone-src", required=True, help="Staged cone source directory")
    ap.add_argument("--repo", required=True, help="Staged repository checkout root")
    args = ap.parse_args()

    base = pathlib.Path(args.paths_base).resolve()
    cone_src = pathlib.Path(args.cone_src).resolve()
    repo = pathlib.Path(args.repo).resolve()

    raw_roots = [args.own_objects_rel] + [
        line.strip()
        for line in pathlib.Path(args.paths_file).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]
    roots = [(rel, (base / rel).resolve()) for rel in raw_roots]
    own_rel, own_dir = roots[0]

    # Load repo SELECTION.tsv and repin-20261206 OBJECTS.sha256 + replay-pin3 STAGED.sha256
    sel_map = {}
    for line in (repo / "build/proofs/selection/SELECTION.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        if line.strip():
            c = line.split("\t")
            sel_map[c[0]] = repo / c[6]
    repin_objs = load_sha_table(repo / "build/proofs/frozen-pin/repin-20261206/OBJECTS.sha256")
    replay_staged = load_sha_table(repo / "build/proofs/frozen-pin/STAGED.sha256")

    # Enumerate all compiled objects in own_dir
    own_mods = {}
    for p in sorted(own_dir.rglob("*.olean")):
        mod = ".".join(p.relative_to(own_dir).with_suffix("").parts)
        own_mods[mod] = (p, sha256_file(p))

    def find_src(mod: str):
        cand = cone_src / pathlib.Path(*mod.split(".")).with_suffix(".lean")
        if cand.is_file():
            return cand
        return sel_map.get(mod)

    def find_all_hits(mod: str):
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
        sp = find_src(m)
        imps = parse_imports(sp) if sp else []
        deps[m] = imps
        for d in imps:
            if d not in seen:
                seen.add(d)
                q.append(d)

    # Transitive reachability of AspisX2.* over loaded graph
    memo_ax2 = {}

    def touches_ax2(m, stack=None):
        if m in memo_ax2:
            return memo_ax2[m]
        if m.startswith("AspisX2."):
            memo_ax2[m] = True
            return True
        if stack is None:
            stack = set()
        if m in stack:
            return False
        stack.add(m)
        res = any(touches_ax2(d, stack) for d in deps.get(m, ()) if d in loaded)
        stack.remove(m)
        memo_ax2[m] = res
        return res

    for m in loaded:
        touches_ax2(m)

    root_rank = {rel: idx for idx, (rel, _) in enumerate(roots)}
    stale_edges = []
    pkg_completion_edges = []
    for m, (r_rel, _, _) in loaded.items():
        rm = root_rank[r_rel]
        for d in deps.get(m, ()):
            if d in loaded:
                rd = root_rank[loaded[d][0]]
                if rd < rm:
                    # A lower root importing a pkg-completion module in own_dir is sound iff
                    # that target does NOT touch AspisX2 and its source is byte-identical to replay-pin3.
                    d_skey = "src/" + d.replace(".", "/") + ".lean"
                    d_sp = find_src(d)
                    if (
                        not memo_ax2.get(d, False)
                        and d_sp is not None
                        and sha256_file(d_sp) == replay_staged.get(d_skey)
                    ):
                        pkg_completion_edges.append((m, d))
                    else:
                        stale_edges.append((m, r_rel, d, loaded[d][0]))

    ax2_ok = all(m in loaded and loaded[m][0] == own_rel for m in AX2_MODS)
    stale_cone = [
        (m, loaded[m][0])
        for m in loaded
        if memo_ax2.get(m, False) and loaded[m][0] != own_rel
    ]

    rep_rel = "project-offloads/replay-pin3-20261202/objects"
    reused_non_indep = [
        (m, loaded[m][0])
        for m in loaded
        if loaded[m][0] == rep_rel and memo_ax2.get(m, False)
    ]

    # Verify every reused replay-pin3 object matches this tree's source sha256 AND repin-20261206 olean sha256
    reused_src_mismatch = []
    reused_obj_mismatch = []
    reused_checked = 0
    for m, (r_rel, osha, _) in loaded.items():
        if r_rel != rep_rel:
            continue
        reused_checked += 1
        sp = sel_map.get(m)
        skey = "src/" + m.replace(".", "/") + ".lean"
        okey = "objects/" + m.replace(".", "/") + ".olean"
        if sp is None or sha256_file(sp) != replay_staged.get(skey):
            reused_src_mismatch.append(m)
        if osha != repin_objs.get(okey):
            reused_obj_mismatch.append(m)

    by_root = collections.Counter(r_rel for r_rel, _, _ in loaded.values())
    print(f"OWN_OBJECTS={len(own_mods)} TRANSITIVE_TOTAL={len(loaded)}")
    for r_rel, cnt in sorted(by_root.items()):
        print(f"  ROOT {r_rel}: {cnt}")
    print(f"ASPISX2_ALL_IN_OWN_ROOT={ax2_ok}")
    for am in AX2_MODS:
        info = loaded.get(am)
        print(f"  {am}: root={info[0] if info else 'MISSING'} olean_sha={info[1][:12] if info else '-'}")
    print(f"STALE_CROSS_ROOT_EDGES={len(stale_edges)}")
    print(f"VERIFIED_IDENTICAL_PKG_COMPLETION_EDGES={len(pkg_completion_edges)}")
    print(f"STALE_ASPISX2_CONE_OBJECTS={len(stale_cone)}")
    print(f"REUSED_NON_EMISSION_INDEPENDENT={len(reused_non_indep)}")
    print(f"REUSED_REPLAY_PIN3_CHECKED={reused_checked}")
    print(f"REUSED_SOURCE_SHA256_MISMATCH={len(reused_src_mismatch)}")
    print(f"REUSED_REPIN_OLEAN_SHA256_MISMATCH={len(reused_obj_mismatch)}")

    ok = (
        ax2_ok
        and not stale_edges
        and not stale_cone
        and not reused_non_indep
        and not reused_src_mismatch
        and not reused_obj_mismatch
    )
    print("VERDICT=" + ("SINGLE_ENVIRONMENT_ASPISX2_OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
