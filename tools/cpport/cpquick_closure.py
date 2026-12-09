#!/usr/bin/env python3
"""CPQUICK closure: import closure of the completeness link (and model) over the tree's module tables,
classified against the QUICK environment's object roots. Reads only the tree and object listings
(object listings and ledgers fetched from the host into --obj-dir; relative root names only).

Classes: (a) object in a quick-proven root with recorded source sha == tree source sha, and every import
is itself (a) or (c); (b) must be compiled; (c) ProverAspis.* translation package (quick, sha-checked).
Modules with an object only in a shared lower root (pv-w32d, replay-pin3) count as (a) only when they do not
depend on ProverAspis (transitively) and the recorded sha equals the tree sha.
"""
import argparse, collections, csv, hashlib, json, pathlib, re, sys

EXT = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible",
       "ImportGraph", "LeanSearchClient", "Aeneas", "Lake"}
TABLES = ["SELECTION.tsv", "SELECTION-PINSTEP-CHANGES.tsv", "SELECTION-RELEASE-DELTA.tsv",
          "SELECTION-COMPLETENESS-DELTA.tsv", "SELECTION-COMPLETENESS-LINK.tsv", "SELECTION-PQ-CHANGES.tsv",
          "SELECTION-PINREPAIR-CHANGES.tsv", "SELECTION-QUICK-REDIRECT-SUPPORT.tsv",
          "SELECTION-QUICK-REDIRECT-REBUILD.tsv", "SELECTION-QUICK-REDIRECT-PAGE.tsv", "SELECTION-QUICK.tsv"]
QUICK_ROOTS = ["rrcarry2", "rrcarry", "quickext", "quick"]   # priority order (first hit is loaded)
SHARED_ROOTS = ["w32d", "replay"]


def parse_imports(path):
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
        if m.group(1).split(".")[0] not in EXT:
            out.append(m.group(1))
    return out


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def modname_of_path(p):
    p = pathlib.PurePosixPath(p)
    return (p.parent.name + "." + p.stem) if p.parent.name in ("ProverAspis", "WrapD") else p.stem


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--obj-dir", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--target", default="CpAlignFinalComposed")
    ap.add_argument("--override-dir", default="", help="sources of the seven shared modules as at 09914f3f685; forced class b")
    a = ap.parse_args()
    repo, od = pathlib.Path(a.repo), pathlib.Path(a.obj_dir)
    sel = repo / "build/proofs/selection"
    m2f, m2t = {}, {}
    for t in TABLES:
        p = sel / t
        if not p.is_file():
            continue
        for r in csv.DictReader(p.open(encoding="utf-8"), delimiter="\t"):
            tp = (r.get("tip_path") or r.get("new_tip_path") or "").strip()
            mod = r["module"].strip()
            if mod and tp and (repo / tp).is_file():
                m2f[mod] = repo / tp
                m2t[mod] = t
    for fp in sorted((repo / "proofs/completeness/real-prover-link").glob("*.lean")):
        m2f.setdefault(fp.stem, fp)
        m2t.setdefault(fp.stem, "real-prover-link")
    SEVEN = ["AspisHonestSpend", "AspisHonestValueTrace", "AspisHonestLinkedTrace", "AspisHonestPublic",
             "AspisHonestDigestBindings", "AspisHonestPlacedCopies", "AspisHonestPlacedClosure"]
    if a.override_dir:
        for m in SEVEN:
            m2f[m] = pathlib.Path(a.override_dir) / f"{m}.lean"
    link = [r["module"] for r in csv.DictReader((sel / "SELECTION-COMPLETENESS-LINK.tsv").open(), delimiter="\t")]
    imps = {}

    def imports_of(m):
        if m not in imps:
            imps[m] = parse_imports(m2f[m]) if m in m2f else None
        return imps[m]

    def closure(roots):
        seen, order = set(), []

        def dfs(m):
            if m in seen:
                return
            seen.add(m)
            for d in (imports_of(m) or []):
                dfs(d)
            order.append(m)
        sys.setrecursionlimit(100000)
        for r in roots:
            dfs(r)
        return order
    full = closure([a.target])
    model_mods = [m for m in m2t if m2t[m] == "SELECTION-COMPLETENESS-DELTA.tsv"]
    allmods = closure(sorted(set(link) | {a.target} | set(model_mods)))
    objs = {r: set(l.strip() for l in open(od / f"objs_{r}.txt") if l.strip()) for r in QUICK_ROOTS + SHARED_ROOTS}
    recsha = {}
    for r in QUICK_ROOTS + ["w32d"]:
        d = collections.defaultdict(str)
        for row in csv.DictReader((od / f"ledger_{r}.tsv").open(), delimiter="\t"):
            if row["exit"] == "0":
                d[modname_of_path(row["target"])] = row["source_sha256"]
        recsha[r] = d
    d = {}
    for l in open(od / "replay_mods.tsv"):
        f = l.rstrip("\n").split("\t")
        mm = re.search(r"sha256=([0-9a-f]{64})", l)
        if len(f) >= 2 and mm and f[1] == "passed":
            d[f[0]] = mm.group(1)
    recsha["replay"] = d
    shared_delta = set(r["module"] for r in csv.DictReader((sel / "SELECTION-COMPLETENESS-DELTA.tsv").open(), delimiter="\t") if r["rule"] == "shared")
    tree_differs = set()
    pa = {}

    def prover_dep(m):
        if m in pa:
            return pa[m]
        pa[m] = False
        if m.startswith("ProverAspis."):
            pa[m] = True
        else:
            pa[m] = any(prover_dep(x) for x in (imports_of(m) or []))
        return pa[m]
    cls, rootof, why = {}, {}, {}
    for m in allmods:
        if m not in m2f:
            cls[m], why[m] = "missing-source", "no source file in tree"
            continue
        ts = sha(m2f[m])
        pd = prover_dep(m)
        hit = None
        for r in QUICK_ROOTS + SHARED_ROOTS:      # first root holding an object is the one Lean loads
            if m in objs[r]:
                if recsha[r].get(m) == ts and not (pd and r in SHARED_ROOTS):
                    hit = r
                break
        sub = list(imports_of(m) or [])
        if m.startswith("ProverAspis."):
            cls[m], rootof[m] = ("c" if hit else "b"), (hit or "")
            continue
        if a.override_dir and m in SEVEN:
            hit = None
            why[m] = "seven shared module at 09914f3f685: always compiled"
        if hit and all(cls.get(x, "b") in ("a", "c") for x in sub):
            cls[m], rootof[m] = "a", hit
        else:
            cls[m] = "b"
            if not hit:
                why[m] = ("object but sha differs" if any(m in objs[r] for r in QUICK_ROOTS + SHARED_ROOTS) else "no object") \
                         + (" (prover-dependent)" if pd else "")
            else:
                why[m] = "import not (a)"
    with open(a.out, "w") as f:
        f.write("module\tsource_path\tclass\troot\tprover_dep\tin_composed_closure\tnote\n")
        fs = set(full)
        for m in allmods:
            f.write(f"{m}\t{(m2f[m].relative_to(repo) if str(m2f[m]).startswith(str(repo)) else 'archive:09914f3f685:'+m2f[m].name) if m in m2f else ''}\t{cls[m]}\t{rootof.get(m,'')}\t{pa.get(m, False)}\t{m in fs}\t{why.get(m,'') or ('OBJECT-SHA-DIFFERS-FROM-TREE-FILE (model compiled against this object)' if m in tree_differs else '')}\n")
    c = collections.Counter(cls.values())
    print("TOTAL", len(allmods), dict(c), "COMPOSED_CLOSURE", len(full), dict(collections.Counter(cls[m] for m in full)))
    print("MODEL", len(model_mods), dict(collections.Counter(cls[m] for m in model_mods if m in cls)))
    print("LINK", len(link), dict(collections.Counter(cls[m] for m in link)))
    json.dump({"order": allmods, "imports": {m: imports_of(m) for m in allmods}, "class": cls, "src": {m: (str(m2f[m].relative_to(repo)) if str(m2f[m]).startswith(str(repo)) else str(m2f[m])) for m in allmods if m in m2f}},
              open(pathlib.Path(a.out).with_suffix(".json"), "w"))


if __name__ == "__main__":
    main()
