#!/usr/bin/env python3
"""Single-version environment verifier for cp-port2 (extended from tools/pinrep/pinrep_env_check.py).

Runs on the build host; prints only relative root names and zero host identifiers.

In default mode for cp-port2:
- ProverAspis.{TypesExternal,Types,FunsExternal,Funs} MUST be loaded from the sealed
  new-emission default root `project-offloads/codex-pv-pinrep-default-20261207/objects`
  (optionally verified against build/proofs/pinrep/SHA256SUMS-default.txt);
- EVERY module in the transitive closure of own_root (`codex-pv-cpport-20261207/objects`)
  that transitively imports ProverAspis.* MUST be loaded ONLY from one of the three
  new-emission roots:
    {own_root, codex-pv-pinrep-default-20261207/objects, codex-g38-pinstep-20261207/objects};
  ZERO ProverAspis-dependent modules may be loaded from any older root (pv-w32d, replay-pin3,
  codex-g32..g36, codex-fee-w16, codex-pv-cptransport-v2);
- NO module loaded from a lower root may import a module that is loaded from a higher root
  (STALE_CROSS_ROOT_EDGES = 0).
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

PA_MODS = [
    "ProverAspis.TypesExternal",
    "ProverAspis.Types",
    "ProverAspis.FunsExternal",
    "ProverAspis.Funs",
]

PINREP_ROOT = "project-offloads/codex-pv-pinrep-default-20261207/objects"
G38_ROOT = "project-offloads/codex-g38-pinstep-20261207/objects"
G39_ROOT = "project-offloads/codex-g39-zero-padding-20261207/objects"
OLD_PORT_ROOT = "project-offloads/codex-pv-cpport-20261207/objects"
CPG39_ROOT = "project-offloads/codex-pv-cpg39-20261207/objects"
CPPORT2_ROOT = "project-offloads/codex-pv-cpport2-20261208/objects"
CPPORT2B_ROOT = "project-offloads/codex-pv-cpport2b-20261208/objects"
CPPORT2C_ROOT = "project-offloads/codex-pv-cpport2c-20261208/objects"
CPPORT2D_ROOT = "project-offloads/codex-pv-cpport2d-20261208/objects"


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
    ap.add_argument("--mode", choices=["default"], default="default")
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
    ap.add_argument("--src-dir", required=True, help="Directory holding own .lean sources")
    ap.add_argument("--tree-imports", required=True, help="JSON map {module: [imports]} for unified tree sources")
    ap.add_argument("--replay-plan", required=True)
    ap.add_argument("--g39-changed", required=True, help="text file: the G39-changed module names")
    ap.add_argument("--affected-tsv", required=True, help="text file: the ported module names (one per line; column 1 of a TSV also works)")
    ap.add_argument("--pinrep-sha256sums", default="", help="Optional SHA256SUMS-default.txt to verify ProverAspis.*")
    args = ap.parse_args()

    base = pathlib.Path(args.paths_base).resolve()
    src_dir = pathlib.Path(args.src_dir).resolve()
    tree_imports = json.loads(pathlib.Path(args.tree_imports).read_text(encoding="utf-8"))
    plan = json.loads(pathlib.Path(args.replay_plan).read_text(encoding="utf-8"))["modules"]

    expected_pa = {}
    if args.pinrep_sha256sums:
        for line in pathlib.Path(args.pinrep_sha256sums).read_text(encoding="utf-8").splitlines():
            parts = line.strip().split()
            if len(parts) == 2:
                mod = parts[1].replace(".olean", "").replace("/", ".")
                if mod in PA_MODS:
                    expected_pa[mod] = parts[0]

    raw_roots = [
        line.strip()
        for line in pathlib.Path(args.paths_file).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]
    roots = [(rel, (base / rel).resolve()) for rel in raw_roots]
    own_rel, own_dir = roots[0]
    new_emission_roots = {own_rel, PINREP_ROOT, G38_ROOT, G39_ROOT, OLD_PORT_ROOT, CPG39_ROOT, CPPORT2_ROOT, CPPORT2B_ROOT, CPPORT2C_ROOT, CPPORT2D_ROOT}

    own_mods = {}
    for p in sorted(own_dir.rglob("*.olean")):
        rel = p.relative_to(own_dir).with_suffix("")
        mod = ".".join(rel.parts)
        own_mods[mod] = (p, sha256_file(p))

    def find_local_src(mod):
        cand = src_dir / pathlib.Path(*mod.split(".")).with_suffix(".lean")
        return cand if cand.is_file() else None

    def find_all_hits(mod):
        orel = pathlib.Path(*mod.split(".")).with_suffix(".olean")
        hits = []
        for r_rel, r_dir in roots:
            cand = r_dir / orel
            if cand.is_file():
                hits.append((r_rel, sha256_file(cand)))
        return hits

    loaded = {}
    deps = {}
    missing_imps = []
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
            imps = parse_imports(sp) if sp else tree_imports.get(m, [])
        elif m in tree_imports:
            imps = tree_imports[m]
        elif m in plan:
            imps = [d for d in plan[m]["deps"] if d.split(".")[0] not in EXT_PREFIXES]
        else:
            imps = []
            missing_imps.append((m, r_rel))
        deps[m] = imps
        for d in imps:
            if d not in seen:
                seen.add(d)
                q.append(d)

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
    root_rank = {rel: idx for idx, (rel, _) in enumerate(roots)}
    stale_edges = []
    for m, (r_rel, _, _) in loaded.items():
        rm = root_rank[r_rel]
        for d in deps.get(m, ()):
            if d in loaded:
                rd = root_rank[loaded[d][0]]
                if rd < rm:
                    stale_edges.append((m, r_rel, d, loaded[d][0]))

    pa_ok = all(
        m in loaded
        and loaded[m][0] == PINREP_ROOT
        and (not expected_pa or loaded[m][1] == expected_pa.get(m))
        for m in PA_MODS
    )
    stale_cone = [
        (m, loaded[m][0])
        for m in loaded
        if memo_pa.get(m, False) and loaded[m][0] not in new_emission_roots
    ]

    print(f"MODE={args.mode} OWN_OBJECTS={len(own_mods)} TRANSITIVE_TOTAL={len(loaded)}")
    for r_rel, cnt in sorted(by_root.items(), key=lambda kv: root_rank[kv[0]]):
        print(f"  ROOT {r_rel}: {cnt}")
    print(f"PROVER_ASPIS_ALL_IN_PINREP_DEFAULT={pa_ok}")
    for pm in PA_MODS:
        info = loaded.get(pm)
        exp = expected_pa.get(pm, "-")
        match = (info[1] == exp) if (info and exp != "-") else "n/a"
        print(f"  {pm}: root={info[0] if info else 'MISSING'} sha={info[1][:12] if info else '-'} pinrep_match={match}")
    print(f"STALE_CROSS_ROOT_EDGES={len(stale_edges)}")
    for e in stale_edges[:10]:
        print("  STALE_EDGE:", e)
    print(f"STALE_PROVER_CONE_OBJECTS={len(stale_cone)}")
    for x in stale_cone[:10]:
        print("  STALE_CONE:", x)
    print(f"UNKNOWN_IMPORT_METADATA={len(missing_imps)}")
    for x in missing_imps[:10]:
        print("  UNKNOWN_META:", x)

    g39_changed = [l.strip() for l in pathlib.Path(args.g39_changed).read_text().split() if l.strip()]
    # G39-changed modules must come from the G39 root or the own root, never an older folder
    g39_bad = [(m, loaded[m][0]) for m in g39_changed if m in loaded and loaded[m][0] not in (own_rel, G39_ROOT)]
    g39_multi = [(m, [h[0] for h in loaded[m][2]]) for m in g39_changed if m in loaded and len(loaded[m][2]) > 1]
    s_mods = [l.split("\t")[0].strip() for l in pathlib.Path(args.affected_tsv).read_text().splitlines() if l.strip()]
    extra_own = sorted(set(own_mods) - set(s_mods))
    s_bad = [(m, loaded[m][0] if m in loaded else "NOT-LOADED") for m in s_mods if m not in loaded or loaded[m][0] != own_rel]
    # any loaded module (any root) whose transitive deps include a G39-changed module must not be in the old port root
    memo_g = {}
    gset = set(g39_changed)
    def touches_g39(m, stack=()):
        if m in memo_g: return memo_g[m]
        if m in stack: return False
        r = any(d in gset or touches_g39(d, stack + (m,)) for d in deps.get(m, ()) if d in loaded or d in gset)
        memo_g[m] = r
        return r
    dep_old = [(m, loaded[m][0]) for m in loaded if touches_g39(m) and loaded[m][0] not in (own_rel, G39_ROOT, CPG39_ROOT, CPPORT2_ROOT, CPPORT2B_ROOT, CPPORT2C_ROOT, CPPORT2D_ROOT)]
    print(f"G39_CHANGED_NOT_FROM_G39_OR_OWN={len(g39_bad)}")
    for x in g39_bad[:10]: print("  G39_BAD:", x)
    print(f"G39_CHANGED_ALSO_PRESENT_IN_OLDER_ROOT(shadowed)={len(g39_multi)}")
    for x in g39_multi[:30]: print("  SHADOWED:", x)
    print(f"PORTED_NOT_FROM_OWN={len(s_bad)} (ported modules listed: {len(s_mods)})")
    print(f"OWN_NOT_IN_PORTED_LIST={len(extra_own)}")
    multi_all = [m for m in loaded if len(loaded[m][2]) > 1]
    print(f"MODULES_WITH_SEVERAL_OBJECT_VERSIONS_ON_PATH(shadowed by path order)={len(multi_all)}")
    for x in s_bad[:20]: print("  S_BAD:", x)
    print(f"G39_DEPENDENT_FROM_OLDER_ROOT={len(dep_old)}")
    for x in dep_old[:20]: print("  G39_DEP_OLD:", x)
    ok = pa_ok and not stale_edges and not stale_cone and not missing_imps and not g39_bad and not s_bad and not dep_old and not extra_own
    print("VERDICT=" + ("SINGLE_ENVIRONMENT_CPPORT2F_OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
