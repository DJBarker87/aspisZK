#!/usr/bin/env python3
"""Gap computation for the redirect-resistance chain in the QUICK environment.

Inputs: the chain's module list (one name per line), a directory holding the chain's own
sources (<Module>.lean), a directory holding sources that are not in the tree yet (carried
sources, <Module>.lean), the unified tree (worktree root) and the sealed quick-root
SHA256SUMS file.  Prints the import closure and the gap, writes the gap table.

Gap = module in the closure that (c) depends on ProverAspis.* (directly or transitively),
(d) has no object in the sealed quick root, and (a) is not one of the chain's own modules.
"""
import argparse, csv, pathlib, re, sys, collections

EXT = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "ProofWidgets",
       "Plausible", "ImportGraph", "LeanSearchClient", "Aeneas", "Lake"}
TABLES = ["SELECTION.tsv", "SELECTION-PINSTEP-CHANGES.tsv", "SELECTION-RELEASE-DELTA.tsv",
          "SELECTION-QUICK.tsv", "SELECTION-QUICK-REDIRECT-SUPPORT.tsv",
          "SELECTION-COMPLETENESS-DELTA.tsv"]


def imports(path):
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
        out.append(m.group(1))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", required=True)
    ap.add_argument("--chain", required=True)
    ap.add_argument("--chain-src", required=True)
    ap.add_argument("--carried-src", action="append", default=[])
    ap.add_argument("--quick-sums", required=True)
    ap.add_argument("--out-closure", default="")
    ap.add_argument("--out-gap", default="")
    ap.add_argument("--out-edges", default="")
    ap.add_argument("--extra-tables", nargs="*", default=[])
    a = ap.parse_args()
    tree = pathlib.Path(a.tree)
    sel = tree / "build/proofs/selection"
    srcmap = {}  # module -> (tip_path, table)
    for t in TABLES + a.extra_tables:
        p = sel / t
        if not p.is_file():
            continue
        with open(p, encoding="utf-8") as f:
            for r in csv.DictReader(f, delimiter="\t"):
                tp = r.get("tip_path") or r.get("new_tip_path")
                if tp:
                    srcmap[r["module"]] = (tp, t)
    # PQ changes table has different columns
    p = sel / "SELECTION-PQ-CHANGES.tsv"
    with open(p, encoding="utf-8") as f:
        for r in csv.DictReader(f, delimiter="\t"):
            srcmap[r["module"]] = (r["new_tip_path"], "SELECTION-PQ-CHANGES.tsv")
    chain = [l.strip() for l in open(a.chain) if l.strip()]
    chain_set = set(chain)
    chain_src = pathlib.Path(a.chain_src)
    carried = {}
    for d in a.carried_src:
        for f in pathlib.Path(d).glob("*.lean"):
            carried[f.stem] = f
    quick = set()
    for line in open(a.quick_sums):
        if line.strip():
            quick.add(line.split(None, 1)[1].strip()[:-6].replace("/", "."))

    def source_of(m):
        if m in chain_set:
            return chain_src / (m + ".lean"), "chain"
        if m in srcmap:
            p = tree / srcmap[m][0]
            return (p if p.is_file() else None), srcmap[m][1]
        if m in carried:
            return carried[m], "CARRIED"
        return None, "MISSING"

    imp = {}
    why = collections.defaultdict(list)  # module -> importers
    unresolved = set()
    q = collections.deque(chain)
    seen = set(chain)
    while q:
        m = q.popleft()
        sp, tab = source_of(m)
        if sp is None:
            unresolved.add(m)
            imp[m] = []
            continue
        ims = [i for i in imports(sp) if i.split(".")[0] not in EXT]
        imp[m] = ims
        for i in ims:
            why[i].append(m)
            if i not in seen:
                seen.add(i)
                q.append(i)
    memo = {}

    def pa(m, stack=()):
        if m in memo:
            return memo[m]
        if m.startswith("ProverAspis."):
            memo[m] = True
            return True
        if m in stack:
            return False
        r = any(pa(d, stack + (m,)) for d in imp.get(m, ()))
        memo[m] = r
        return r

    rows = []
    for m in sorted(seen):
        sp, tab = source_of(m)
        a_chain = m in chain_set
        c = pa(m)
        d = m in quick
        gap = c and not d and not a_chain
        if a_chain:
            shown = f"lean/refine/{m}.lean@aspis/rr-rehome-20261207:5ffc1d021e7"
        elif sp and str(sp).startswith(str(tree)):
            shown = str(sp.relative_to(tree))
        elif sp:
            shown = "carried-source:" + sp.name
        else:
            shown = "MISSING FROM TREE"
        rows.append((m, a_chain, tab, shown, c, d, gap,
                     ",".join(sorted(set(why.get(m, [])))[:3])))
    n_chain = len(chain_set)
    print(f"CLOSURE_TOTAL={len(seen)} CHAIN={n_chain} NON_CHAIN={len(seen)-n_chain}")
    print(f"PA_DEPENDENT_NON_CHAIN={sum(1 for r in rows if r[4] and not r[1])}")
    print(f"IN_QUICK_ROOT_NON_CHAIN_PA={sum(1 for r in rows if r[4] and not r[1] and r[5])}")
    gaps = [r for r in rows if r[6]]
    print(f"GAP={len(gaps)}")
    print("UNRESOLVED_NO_SOURCE=" + ",".join(sorted(unresolved)))
    if a.out_closure:
        with open(a.out_closure, "w") as f:
            f.write("module\tchain\ttable\tsource\tprover_dep\tin_quick_root\tgap\timported_by\n")
            for r in rows:
                f.write("\t".join(str(x) for x in r) + "\n")
    if a.out_edges:
        with open(a.out_edges, "w") as f:
            for m in sorted(imp):
                f.write(m + "\t" + ",".join(imp[m]) + "\n")
    if a.out_gap:
        with open(a.out_gap, "w") as f:
            f.write("module\tsource\twhy_in_closure\n")
            for r in gaps:
                src = r[3] if r[2] != "MISSING" else "MISSING FROM TREE"
                f.write(f"{r[0]}\t{src}\tis imported by {r[7].replace(',', ', ')}\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
