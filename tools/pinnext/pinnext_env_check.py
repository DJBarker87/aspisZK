#!/usr/bin/env python3
"""Single-version environment verifier for pin-next (QUICK prover build).

Adapted from tools/pinrep/pinrep_env_check.py.
Runs on the build host; prints only relative root names and zero host identifiers.

In addition to the single-environment checks:
- FAILS unless ProverAspis/Funs.olean on the path has the 16-hex sha256 prefix
  recorded in tools/pinnext/TARGET.txt;
- FAILS if any path entry in --paths-file is not in tools/pinnext/base_paths.txt
  or explicitly allowed via --allow-root.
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

BASE_DEPS = [
    "AspisShared.TypesExternal",
    "AspisShared.FunsExternal",
    "AspisX1.TypesExternal",
    "AspisX1.Types",
    "AspisX1.FunsExternal",
    "AspisX1.Funs",
    "AspisX2.TypesExternal",
    "AspisX2.Types",
    "AspisX2.FunsExternal",
    "AspisX2.Funs",
]


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_target_prefix(target_path: pathlib.Path) -> str:
    text = target_path.read_text(encoding="utf-8").strip()
    m = re.search(r"ProverAspis/Funs\.olean\s+sha256\s+prefix\s+([0-9a-fA-F]{16})\b", text)
    if not m:
        raise ValueError(f"TARGET.txt missing valid 16-hex ProverAspis/Funs.olean prefix: {text}")
    return m.group(1).lower()


def read_nonempty_lines(p: pathlib.Path):
    return [
        line.strip()
        for line in p.read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]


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
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
    ap.add_argument("--manifest", required=True)
    ap.add_argument("--src-base", required=True)
    ap.add_argument("--target-file", default="tools/pinnext/TARGET.txt")
    ap.add_argument("--base-paths-file", default="tools/pinnext/base_paths.txt")
    ap.add_argument("--allow-root", action="append", default=[])
    args = ap.parse_args()

    base = pathlib.Path(args.paths_base).resolve()
    src_base = pathlib.Path(args.src_base).resolve()
    cfg = json.loads(pathlib.Path(args.manifest).read_text(encoding="utf-8"))
    search_dirs = [(src_base / d).resolve() for d in cfg["search"]]

    try:
        expected_pa_prefix = parse_target_prefix(pathlib.Path(args.target_file))
    except ValueError as ex:
        print(f"ERROR: {ex}", file=sys.stderr)
        print("VERDICT=FAILED")
        return 1

    allowed_roots = set(read_nonempty_lines(pathlib.Path(args.base_paths_file))) | set(args.allow_root)
    raw_roots = read_nonempty_lines(pathlib.Path(args.paths_file))
    disallowed = [r for r in raw_roots if r not in allowed_roots]
    if disallowed:
        print("DISALLOWED_PATH_ENTRIES=" + str(len(disallowed)))
        for d in disallowed:
            print("  DISALLOWED:", d)
        print("VERDICT=FAILED")
        return 1

    roots = [(rel, (base / rel).resolve()) for rel in raw_roots]
    own_rel, own_dir = roots[0]

    own_mods = {}
    if own_dir.is_dir():
        for p in sorted(own_dir.rglob("*.olean")):
            rel = p.relative_to(own_dir).with_suffix("")
            mod = ".".join(rel.parts)
            own_mods[mod] = (p, sha256_file(p))

    def find_local_src(mod):
        rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        for d in search_dirs:
            cand = d / rel
            if cand.is_file():
                return cand
        return None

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
    seeds = sorted(set(own_mods.keys()) | set(PA_MODS) | set(BASE_DEPS))
    q = collections.deque(seeds)
    seen = set(seeds)

    while q:
        m = q.popleft()
        if m in loaded:
            continue
        hits = find_all_hits(m)
        if not hits:
            continue
        r_rel, sha = hits[0]
        loaded[m] = (r_rel, sha, hits)
        sp = find_local_src(m)
        imps = parse_imports(sp) if sp else []
        deps[m] = imps
        for d in imps:
            if d not in seen:
                seen.add(d)
                q.append(d)

    pa_funs_info = loaded.get("ProverAspis.Funs")
    pa_prefix_ok = (
        pa_funs_info is not None
        and pa_funs_info[1].startswith(expected_pa_prefix)
    )
    pa_all_present = all(m in loaded for m in PA_MODS)

    root_rank = {rel: idx for idx, (rel, _) in enumerate(roots)}
    stale_edges = []
    for m, (r_rel, _, _) in loaded.items():
        rm = root_rank[r_rel]
        for d in deps.get(m, ()):
            if d in loaded:
                rd = root_rank[loaded[d][0]]
                if rd < rm:
                    stale_edges.append((m, r_rel, d, loaded[d][0]))

    by_root = collections.Counter(r_rel for r_rel, _, _ in loaded.values())
    print(f"OWN_OBJECTS={len(own_mods)} TRANSITIVE_TOTAL={len(loaded)}")
    for r_rel, cnt in sorted(by_root.items()):
        print(f"  ROOT {r_rel}: {cnt}")
    print(f"PROVER_ASPIS_ALL_PRESENT={pa_all_present}")
    print(f"PROVER_ASPIS_FUNS_PREFIX_OK={pa_prefix_ok} (expected={expected_pa_prefix})")
    for pm in PA_MODS:
        info = loaded.get(pm)
        print(f"  {pm}: root={info[0] if info else 'MISSING'} sha={info[1][:16] if info else '-'}")
    print(f"STALE_CROSS_ROOT_EDGES={len(stale_edges)}")
    for e in stale_edges[:10]:
        print("  STALE_EDGE:", e)

    ok = pa_all_present and pa_prefix_ok and not stale_edges
    print("VERDICT=" + ("PINNEXT_ENVIRONMENT_OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
