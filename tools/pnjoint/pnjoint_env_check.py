#!/usr/bin/env python3
"""Single-version environment verifier for pn-joint-20261208 (pin-next QUICK).

Checks:
- All four Funs.olean 16-hex sha256 prefixes from tools/pinnext/TARGET.txt:
  ProverAspis.Funs, AspisX1.Funs, AspisX2.Funs, WrapD.Funs;
- Only allowed roots on --paths-file;
- No two roots on --paths-file share a top-level directory name (prevents Lean 4
  findOLean directory shadowing);
- One version per module (0 multi-root modules, 0 stale cross-root edges);
- Nothing loaded from an unnamed root.
"""
import argparse
import collections
import hashlib
import pathlib
import re
import sys

EXT_PREFIXES = {
    "Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq",
    "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas",
    "AeneasMeta", "Lake", "Cli",
}

REQUIRED_PREFIX_PATTERNS = {
    "ProverAspis.Funs": r"ProverAspis/Funs\.olean\s+sha256\s+prefix\s+([0-9a-fA-F]{16})\b",
    "AspisX1.Funs": r"AspisX1/Funs\.olean\s+sha256\s+prefix\s+([0-9a-fA-F]{16})\b",
    "AspisX2.Funs": r"AspisX2/Funs\.olean\s+sha256\s+prefix\s+([0-9a-fA-F]{16})\b",
    "WrapD.Funs": r"WrapD/Funs\.olean\s+sha256\s+prefix\s+([0-9a-fA-F]{16})\b",
}

BASE_MODS = [
    "ProverAspis.TypesExternal", "ProverAspis.Types", "ProverAspis.FunsExternal", "ProverAspis.Funs",
    "WrapD.TypesExternal", "WrapD.Types", "WrapD.FunsExternal", "WrapD.Funs",
    "AspisShared.TypesExternal", "AspisShared.FunsExternal",
    "AspisX1.TypesExternal", "AspisX1.Types", "AspisX1.FunsExternal", "AspisX1.Funs",
    "AspisX2.TypesExternal", "AspisX2.Types", "AspisX2.FunsExternal", "AspisX2.Funs",
]


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_target_prefixes(target_path: pathlib.Path):
    text = target_path.read_text(encoding="utf-8").strip()
    out = {}
    for mod, pat in REQUIRED_PREFIX_PATTERNS.items():
        m = re.search(pat, text)
        if not m:
            raise ValueError(f"TARGET.txt missing 16-hex prefix for {mod}")
        out[mod] = m.group(1).lower()
    return out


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
    ap.add_argument("--src-base", required=True)
    ap.add_argument("--target-file", default="tools/pinnext/TARGET.txt")
    ap.add_argument("--base-paths-file", default="tools/pinnext/base_paths.txt")
    ap.add_argument("--allow-root", action="append", default=[])
    args = ap.parse_args()

    base = pathlib.Path(args.paths_base).resolve()
    src_base = pathlib.Path(args.src_base).resolve()

    expected_prefixes = parse_target_prefixes(pathlib.Path(args.target_file))
    base_roots = set(read_nonempty_lines(pathlib.Path(args.base_paths_file)))
    allowed_roots = base_roots | set(args.allow_root)
    raw_roots = read_nonempty_lines(pathlib.Path(args.paths_file))
    disallowed = [r for r in raw_roots if r not in allowed_roots]
    if disallowed:
        print(f"DISALLOWED_PATH_ENTRIES={len(disallowed)}")
        for d in disallowed:
            print("  DISALLOWED:", d)
        print("VERDICT=FAILED")
        return 1

    roots = [(rel, (base / rel).resolve()) for rel in raw_roots]
    own_rel, own_dir = roots[0]

    # Check that no two roots share a top-level directory name
    top_dirs = collections.defaultdict(list)
    for rel, r_dir in roots:
        if r_dir.is_dir():
            for entry in sorted(r_dir.iterdir()):
                if entry.is_dir() and not entry.name.startswith("."):
                    top_dirs[entry.name].append(rel)
    shared_top_dirs = {k: v for k, v in top_dirs.items() if len(v) > 1}

    own_mods = {}
    if own_dir.is_dir():
        for p in sorted(own_dir.rglob("*.olean")):
            rel = p.relative_to(own_dir).with_suffix("")
            mod = ".".join(rel.parts)
            own_mods[mod] = (p, sha256_file(p))

    def find_local_src(mod):
        cand = src_base / pathlib.Path(*mod.split(".")).with_suffix(".lean")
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
    seeds = sorted(set(own_mods.keys()) | set(BASE_MODS))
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

    prefixes_ok = True
    for mod, exp in sorted(expected_prefixes.items()):
        info = loaded.get(mod)
        ok_m = info is not None and info[1].startswith(exp)
        if not ok_m:
            prefixes_ok = False
        print(f"PREFIX {mod}: ok={ok_m} expected={exp} got={info[1][:16] if info else 'MISSING'} root={info[0] if info else '-'}")

    root_rank = {rel: idx for idx, (rel, _) in enumerate(roots)}
    stale_edges = []
    for m, (r_rel, _, _) in loaded.items():
        rm = root_rank[r_rel]
        for d in deps.get(m, ()):
            if d in loaded:
                rd = root_rank[loaded[d][0]]
                if rd < rm:
                    stale_edges.append((m, r_rel, d, loaded[d][0]))

    multi_hits = [(m, [h[0] for h in hits]) for m, (_, _, hits) in loaded.items() if len(hits) > 1]

    by_root = collections.Counter(r_rel for r_rel, _, _ in loaded.values())
    print(f"OWN_OBJECTS={len(own_mods)} TRANSITIVE_TOTAL={len(loaded)}")
    for r_rel, cnt in sorted(by_root.items()):
        print(f"  ROOT {r_rel}: {cnt}")
    print(f"SHARED_TOP_LEVEL_DIRS={len(shared_top_dirs)}")
    for dname, rlist in sorted(shared_top_dirs.items()):
        print(f"  SHARED_DIR {dname}: {rlist}")
    print(f"STALE_CROSS_ROOT_EDGES={len(stale_edges)}")
    for e in stale_edges[:10]:
        print("  STALE_EDGE:", e)
    print(f"MULTI_ROOT_MODULES={len(multi_hits)}")
    for mh in multi_hits[:10]:
        print("  MULTI:", mh)

    ok = prefixes_ok and not shared_top_dirs and not stale_edges and not multi_hits
    print("VERDICT=" + ("PNJOINT_ENVIRONMENT_OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
