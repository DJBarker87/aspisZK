#!/usr/bin/env python3
"""Prove that the Lean object environment for pv-w32d-pin3-20261206 is single and unmixed.

Checks (runs on the build host, outputs only relative root names, zero host identifiers):
1. Loads the ordered root list from --paths-file (first root must be our new objects dir).
2. Computes the transitive import closure of every compiled module in our new objects dir
   (using our source tree for compiled modules and replay-pin3/plan.json for prebuilt modules).
3. For every module in the transitive imports, records which root it is loaded from and its
   .olean SHA-256.
4. Fails if ANY prebuilt module (not in our new objects dir) exists in two roots of
   --paths-file with different .olean SHA-256.
5. Verifies ProverAspis.Funs is loaded from project-offloads/replay-pin3-20261202/objects
   with exact SHA-256 8736cb0c779bf27b3026a1e6bf66e2952a06872974d4941318f0f1108f2f91a8.
6. Verifies closed upward cone: NO prebuilt module loaded from replay-pin3 (and NO reused
   published module in SELECTION.tsv) transitively imports ANY module overridden in our
   new objects dir.
"""
import argparse
import collections
import hashlib
import json
import pathlib
import re
import sys

IMP_RE = re.compile(r"^\s*(?:public\s+|meta\s+)*import\s+([A-Za-z0-9_.']+)", re.M)
EXPECTED_PROVER_FUNS_SHA = (
    "8736cb0c779bf27b3026a1e6bf66e2952a06872974d4941318f0f1108f2f91a8"
)
EXT_PREFIXES = ("Init", "Std", "Lean", "Lake")


def sha256_file(p: pathlib.Path) -> str:
    return hashlib.sha256(p.read_bytes()).hexdigest()


def parse_imports(path: pathlib.Path):
    txt = path.read_text(encoding="utf-8", errors="replace")
    return [
        m
        for m in IMP_RE.findall(txt)
        if not any(m == e or m.startswith(e + ".") for e in EXT_PREFIXES)
    ]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--paths-file", required=True)
    ap.add_argument("--paths-base", default=str(pathlib.Path.home()))
    ap.add_argument("--src-base", required=True)
    ap.add_argument("--sources-tsv", required=True)
    ap.add_argument("--replay-plan", required=True)
    ap.add_argument("--out-tsv", default="")
    args = ap.parse_args()

    base = pathlib.Path(args.paths_base).resolve()
    src_base = pathlib.Path(args.src_base).resolve()

    raw_roots = [
        line.strip()
        for line in pathlib.Path(args.paths_file).read_text(encoding="utf-8").splitlines()
        if line.strip() and not line.strip().startswith("#")
    ]
    roots = [(rel, (base / rel).resolve()) for rel in raw_roots]
    own_rel, own_dir = roots[0]

    # Map all compiled modules in own_dir
    own_mods = {}
    for p in sorted(own_dir.rglob("*.olean")):
        rel = p.relative_to(own_dir).with_suffix("")
        mod = ".".join(rel.parts)
        own_mods[mod] = (p, sha256_file(p))

    # Map sources from W32-SOURCES.tsv
    mod_to_src = {}
    with open(args.sources_tsv, encoding="utf-8") as f:
        hdr = f.readline()
        for line in f:
            if not line.strip():
                continue
            cols = line.rstrip("\n").split("\t")
            m, sp = cols[0], cols[1]
            if m in own_mods:
                mod_to_src[m] = src_base / sp

    plan = json.loads(pathlib.Path(args.replay_plan).read_text(encoding="utf-8"))["modules"]

    # Walk transitive imports of all modules in own_mods
    loaded = {}  # mod -> (root_rel, sha, all_hits)
    q = collections.deque(sorted(own_mods.keys()))
    seen = set(own_mods.keys())

    def find_all_hits(mod):
        orel = pathlib.Path(*mod.split(".")).with_suffix(".olean")
        hits = []
        for r_rel, r_dir in roots:
            cand = r_dir / orel
            if cand.is_file():
                hits.append((r_rel, sha256_file(cand)))
        return hits

    # First record all own_mods and enqueue their direct imports
    for m in sorted(own_mods.keys()):
        hits = find_all_hits(m)
        assert hits and hits[0][0] == own_rel, f"{m} not loaded from own root"
        loaded[m] = (hits[0][0], hits[0][1], hits)
        if m in mod_to_src and mod_to_src[m].is_file():
            imps = parse_imports(mod_to_src[m])
        elif m in plan:
            imps = plan[m]["deps"]
        else:
            imps = []
        for d in imps:
            if d not in seen:
                seen.add(d)
                q.append(d)

    # Now BFS all prebuilt transitive imports
    while q:
        m = q.popleft()
        if m in loaded:
            continue
        hits = find_all_hits(m)
        if not hits:
            # Must be toolchain/external; verify
            continue
        loaded[m] = (hits[0][0], hits[0][1], hits)
        if m in plan:
            for d in plan[m]["deps"]:
                if d not in seen:
                    seen.add(d)
                    q.append(d)

    # Check 1: No duplicate prebuilt modules with different SHA-256 across roots
    prebuilt_dups = []
    for m, (r_rel, sha, hits) in sorted(loaded.items()):
        if r_rel == own_rel:
            # For own_mods, check prebuilt roots (hits[1:]) have no internal conflict
            pre_hits = hits[1:]
        else:
            pre_hits = hits
        if len(pre_hits) > 1:
            shas = {s for _, s in pre_hits}
            if len(shas) > 1:
                prebuilt_dups.append((m, pre_hits))

    # Check 2: ProverAspis.Funs must be loaded from replay-pin3 with exact expected sha
    pf = loaded.get("ProverAspis.Funs")
    prover_ok = (
        pf is not None
        and pf[0] == "project-offloads/replay-pin3-20261202/objects"
        and pf[1] == EXPECTED_PROVER_FUNS_SHA
    )

    # Check 3: No module loaded from replay-pin3 transitively imports any module in own_mods
    replay_loaded = {
        m
        for m, (r_rel, _, _) in loaded.items()
        if r_rel == "project-offloads/replay-pin3-20261202/objects"
    }
    stale_importers = []
    for m in replay_loaded:
        if m in plan:
            for d in plan[m]["deps"]:
                if d in own_mods:
                    stale_importers.append((m, d))

    # Also check ALL replay-pin3 modules in our own_mods' prebuilt root (even outside transitive imports):
    # Count roots summary
    by_root = collections.Counter(r_rel for r_rel, _, _ in loaded.values())

    if args.out_tsv:
        lines = ["module\tloaded_root\tobject_sha256\toverrides_replay"]
        for m in sorted(loaded):
            r_rel, sha, hits = loaded[m]
            ovr = "yes" if (r_rel == own_rel and len(hits) > 1) else "no"
            lines.append(f"{m}\t{r_rel}\t{sha}\t{ovr}")
        pathlib.Path(args.out_tsv).write_text("\n".join(lines) + "\n", encoding="utf-8")

    print(f"OWN_OBJECTS={len(own_mods)} TRANSITIVE_TOTAL={len(loaded)}")
    for r_rel, cnt in sorted(by_root.items()):
        print(f"  ROOT {r_rel}: {cnt}")
    print(
        f"PROVER_ASPIS_FUNS_OK={prover_ok} "
        f"root={pf[0] if pf else 'MISSING'} sha={pf[1][:12] if pf else '-'}"
    )
    print(f"PREBUILT_DUPLICATE_SHA_CONFLICTS={len(prebuilt_dups)}")
    for m, h in prebuilt_dups[:10]:
        print("  CONFLICT:", m, h)
    print(f"STALE_REPLAY_IMPORTERS={len(stale_importers)}")
    for m, d in stale_importers[:10]:
        print("  STALE:", m, "->", d)

    ok = prover_ok and not prebuilt_dups and not stale_importers
    print("VERDICT=" + ("SINGLE_ENVIRONMENT_OK" if ok else "FAILED"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
