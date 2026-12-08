#!/usr/bin/env python3
"""Compute AFFECTED-MODULES.tsv and dependency-ordered DIRECT module lists across
Sets (i)-(v) for gm-pinstep.

Sets and owners:
  (i)   published SELECTION.tsv modules at 2f3cf56c78a
          owner: zk-de (except rule sound-only -> sound-only, fund-v3 -> fund-v3)
  (ii)  privacy release sources at archive/wip/privacy/pv-release-src
          (evidence/r2l-pin3-20261202/{lean-fix35,lean-wrapd,lean-final2,lean-rsup,lean-fix32/core},
           w32/SELECTION-QUICK.tsv non-emission, and archive/wip/privacy/release-map
           build/proofs/selection/SELECTION-RELEASE-DELTA.tsv)
          owner: zk-de
  (iii) completeness link at archive/wip/privacy/cp-link (evidence/r2l-pin3-20261202/lean-cp)
          owner: zk-de
  (iv)  completeness G32 to G37b at archive/codex/completeness-refusal4-20261206
          and archive/codex/completeness-walletlink-20261207
          owner: zk-ed
  (v)   redirect page chain at CURRENT tip of archive/aspis/rr3-fastdec2-20261203
          owner: zk-c4

Usage:
  python3 tools/pinstep/affected_modules.py \
    --changed-decls docs/privacy/CHANGED-DECLS.tsv \
    --externals docs/privacy/EXTERNALS-BEFORE-AFTER.tsv \
    --out-tsv docs/privacy/AFFECTED-MODULES.tsv \
    --out-summary docs/privacy/AFFECTED-SUMMARY.json
"""
from collections import defaultdict, deque
from pathlib import Path
import argparse, csv, json, re, subprocess, sys

IMPORT_RE = re.compile(r"^\s*(?:public\s+)?import\s+([A-Za-z0-9_.']+)", re.M)

# Row binder names / definitions removed by the 11 pin-step commits
REMOVED_ROW_BINDERS = [
    "StdRangeInclusiveContains",
    "StdRangeContainsUsize",
    "StdFeeAndThenTransfer22",
    "StdFeeAndThenWithdrawal22",
    "StdOptionEqU32",
    "StdOptionEqQM31Total",
    "StdOptionEqQM31",
    "StdVecAsSliceRow",
    "StdVecAsSliceQM31Adopted16Nov",
    "StdTryFromVecQM31Row",
    "StdArrayTryFromVecAdopted16Nov",
    "OptionAsRefCommitmentRow",
    "StdArrayMapIdentityM31",
    "StdVecReserveContents",
    "StdVecReserveRows72Success",
]

# Short leaf names that are common words in Lean and require namespace/open context
# (unless matched in qualified form `mod.leaf`).
AMBIGUOUS_LEAVES = {
    "digest", "as_rows", "node_kind", "zero_kind", "late_row",
    "contains", "and_then", "as_slice", "try_from", "as_ref", "reserve",
    "closure", "closure_1", "closure_2", "body",
}


def git_run(*args) -> str:
    return subprocess.check_output(["git", *args], text=True)


def git_rev_parse(ref: str) -> str:
    return git_run("rev-parse", ref).strip()


def git_batch_read(specs: list[str]) -> dict[str, str]:
    """Read many `<rev>:<path>` blobs in one `git cat-file --batch` call."""
    if not specs:
        return {}
    proc = subprocess.Popen(
        ["git", "cat-file", "--batch"],
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
    )
    payload = ("\n".join(specs) + "\n").encode("utf-8")
    out, _ = proc.communicate(payload)
    res = {}
    pos = 0
    n = len(out)
    for spec in specs:
        nl = out.index(b"\n", pos)
        header = out[pos:nl].decode("utf-8", errors="replace")
        pos = nl + 1
        if header.endswith(" missing"):
            continue
        parts = header.split()
        size = int(parts[2])
        content = out[pos:pos + size].decode("utf-8", errors="replace")
        pos += size + 1  # trailing newline
        res[spec] = content
    return res


def parse_imports(text: str) -> list[str]:
    return IMPORT_RE.findall(text)


def load_search_terms(changed_decls_path: Path, externals_path: Path):
    """Build exact regex patterns for:
      1. Qualified changed declaration names (from CHANGED-DECLS.tsv)
      2. Unambiguous unique suffix forms (e.g. `pair_forest_copy_builder.node_kind`,
         `compile_pool_v1_pair_forest_private_transfer_merged_c1_v1`, etc.)
      3. Removed external names (from EXTERNALS-BEFORE-AFTER.tsv)
      4. Removed row binder names (REMOVED_ROW_BINDERS)
    Returns list of (label, compiled_regex, require_prover_cone: bool).
    """
    patterns = []
    seen = set()

    def add_pat(label: str, raw_term: str, req_cone: bool = False):
        key = (label, raw_term)
        if key in seen:
            return
        seen.add(key)
        rx = re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(raw_term) + r"(?![A-Za-z0-9_'])")
        patterns.append((label, (raw_term, rx), req_cone))

    with changed_decls_path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            decl = row["declaration"].strip()
            # Full name (ProverAspis symbol -> requires ProverAspis cone)
            add_pat(decl, decl, req_cone=True)
            # Never strip the parent type/closure before `.Insts.` (e.g. CoreOpsFunctionFnMut... is shared across closures)
            if ".Insts." in decl:
                idx_insts = decl.index(".Insts.")
                prefix_parts = decl[:idx_insts].split(".")
                if len(prefix_parts) >= 2:
                    short_insts = ".".join(prefix_parts[-2:]) + decl[idx_insts:]
                    add_pat(decl, short_insts, req_cone=True)
                continue
            parts = decl.split(".")
            # Two-part suffix `mod.fn` (or `mod.fn.body`)
            if len(parts) >= 2:
                two = ".".join(parts[-2:])
                if parts[-1] == "body" and len(parts) >= 3:
                    two = ".".join(parts[-3:])
                if two not in ("Option.and_then", "Option.as_ref", "Range.contains",
                               "RangeInclusive.contains", "Vec.as_slice", "Vec.reserve",
                               "CoreConvertTryFromVecVec.try_from"):
                    add_pat(decl, two, req_cone=True)
            # Unique leaf name (long Rust function names not in AMBIGUOUS_LEAVES)
            leaf = parts[-1]
            if leaf not in AMBIGUOUS_LEAVES and len(leaf) >= 12:
                add_pat(decl, leaf, req_cone=True)
            # For `pair_forest_copy_builder.{node_kind,zero_kind,late_row,digest}` and
            # `host_semantic.as_rows`, also catch open-namespace leaf use when file opens that module
            if len(parts) >= 2 and parts[-1] in ("node_kind", "zero_kind", "late_row", "digest", "as_rows"):
                parent = parts[-2]
                rx_leaf = re.compile(r"(?<![A-Za-z0-9_'])" + re.escape(leaf) + r"(?![A-Za-z0-9_'])")
                rx_open = re.compile(r"^\s*open\b[^\n]*" + re.escape(parent) + r"\b", re.M)
                patterns.append((decl, ("OPEN", parent, leaf, rx_open, rx_leaf), True))

    with externals_path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            if row["status"].strip() == "removed":
                decl = row["declaration"].strip()
                # External names like core.option.Option.as_ref also exist in AspisX2 (Pool),
                # so match them ONLY inside the ProverAspis import cone!
                add_pat(decl, decl, req_cone=True)
                if ".Insts." not in decl:
                    parts = decl.split(".")
                    if len(parts) >= 2:
                        add_pat(decl, ".".join(parts[-2:]), req_cone=True)

    for binder in REMOVED_ROW_BINDERS:
        add_pat(binder, binder, req_cone=False)

    return patterns


def collect_sets():
    """Return list of module entries:
      dict(module, branch, path, set_id, owner, rule, git_spec)
    and commit hashes of every queried branch.
    """
    commits = {
        "main": "2f3cf56c78a",
        "pv-release-src": git_rev_parse("archive/wip/privacy/pv-release-src"),
        "release-map": git_rev_parse("archive/wip/privacy/release-map"),
        "cp-link": git_rev_parse("archive/wip/privacy/cp-link"),
        "completeness-refusal4": git_rev_parse("archive/codex/completeness-refusal4-20261206"),
        "completeness-walletlink": git_rev_parse("archive/codex/completeness-walletlink-20261207"),
        "rr3-fastdec2": git_rev_parse("archive/aspis/rr3-fastdec2-20261203"),
    }

    entries = []

    # Set (i): published SELECTION.tsv at 2f3cf56c78a (non-emission)
    sel_txt = git_run("show", "2f3cf56c78a:build/proofs/selection/SELECTION.tsv")
    for row in csv.DictReader(sel_txt.splitlines(), delimiter="\t"):
        rule = row["rule"].strip()
        if rule == "emission":
            continue
        mod = row["module"].strip()
        tip_path = row["tip_path"].strip()
        if rule in ("sound-only", "fund-v3"):
            owner = rule
        else:
            owner = "zk-de"
        entries.append({
            "module": mod,
            "branch": "2f3cf56c78a",
            "path": tip_path,
            "source": f"2f3cf56c78a:{tip_path}",
            "set": "(i) SELECTION.tsv",
            "owner": owner,
            "rule": rule,
            "git_spec": f"2f3cf56c78a:{tip_path}",
        })

    # Set (ii): privacy release sources at archive/wip/privacy/pv-release-src + release-map delta
    seen_ii = set()
    pv_ref = "archive/wip/privacy/pv-release-src"
    for subdir in ("lean-fix35", "lean-wrapd", "lean-final2", "lean-rsup", "lean-fix32/core"):
        prefix = f"evidence/r2l-pin3-20261202/{subdir}"
        files = [l.strip() for l in git_run("ls-tree", "-r", "--name-only", pv_ref, prefix).splitlines() if l.strip().endswith(".lean")]
        for p in sorted(files):
            mod = Path(p).stem
            if mod in seen_ii:
                continue
            seen_ii.add(mod)
            entries.append({
                "module": mod,
                "branch": "archive/wip/privacy/pv-release-src",
                "path": p,
                "source": f"archive/wip/privacy/pv-release-src:{p}",
                "set": "(ii) pv-release-src",
                "owner": "zk-de",
                "rule": subdir,
                "git_spec": f"{pv_ref}:{p}",
            })

    # w32/SELECTION-QUICK.tsv non-emission
    sq_txt = git_run("show", f"{pv_ref}:evidence/r2l-pin3-20261202/w32/SELECTION-QUICK.tsv")
    for row in csv.DictReader(sq_txt.splitlines(), delimiter="\t"):
        if row["rule"].strip() == "emission":
            continue
        mod = row["module"].strip()
        p = row["source_path"].strip()
        if mod in seen_ii:
            continue
        seen_ii.add(mod)
        entries.append({
            "module": mod,
            "branch": "archive/wip/privacy/pv-release-src",
            "path": p,
            "source": f"archive/wip/privacy/pv-release-src:{p}",
            "set": "(ii) pv-release-src",
            "owner": "zk-de",
            "rule": "w32/SELECTION-QUICK",
            "git_spec": f"{pv_ref}:{p}",
        })

    # release-map SELECTION-RELEASE-DELTA.tsv
    rd_txt = git_run("show", "archive/wip/privacy/release-map:build/proofs/selection/SELECTION-RELEASE-DELTA.tsv")
    for row in csv.DictReader(rd_txt.splitlines(), delimiter="\t"):
        if row["rule"].strip() == "emission":
            continue
        mod = row["module"].strip()
        p = row["source_path"].strip()
        c = row["commit"].strip()
        if mod in seen_ii:
            continue
        seen_ii.add(mod)
        entries.append({
            "module": mod,
            "branch": f"archive/wip/privacy/release-map@{c}",
            "path": p,
            "source": f"archive/wip/privacy/pv-release-src@{c}:{p}",
            "set": "(ii) pv-release-src",
            "owner": "zk-de",
            "rule": "SELECTION-RELEASE-DELTA",
            "git_spec": f"{c}:{p}",
        })

    # Set (iii): completeness link at archive/wip/privacy/cp-link (lean-cp)
    cp_ref = "archive/wip/privacy/cp-link"
    cp_files = [l.strip() for l in git_run("ls-tree", "-r", "--name-only", cp_ref, "evidence/r2l-pin3-20261202/lean-cp").splitlines() if l.strip().endswith(".lean")]
    for p in sorted(cp_files):
        mod = Path(p).stem
        entries.append({
            "module": mod,
            "branch": cp_ref,
            "path": p,
            "source": f"{cp_ref}:{p}",
            "set": "(iii) cp-link",
            "owner": "zk-de",
            "rule": "lean-cp",
            "git_spec": f"{cp_ref}:{p}",
        })

    # Set (iv): completeness G32 to G37b at refusal4 and walletlink
    # refusal4 is an ancestor of walletlink; walletlink adds g37/ on top of refusal4.
    # Include all G32..G37b modules (AspisHonest*, AspisCompleteness*, AspisRefusal*, g35/*, g36/*, g37/*).
    wl_ref = "archive/codex/completeness-walletlink-20261207"
    r4_ref = "archive/codex/completeness-refusal4-20261206"
    r4_set = set(git_run("ls-tree", "-r", "--name-only", r4_ref, "docs/research/future-version/lean/refine").splitlines())
    wl_files = [l.strip() for l in git_run("ls-tree", "-r", "--name-only", wl_ref, "docs/research/future-version/lean/refine").splitlines() if l.strip().endswith(".lean")]
    for p in sorted(wl_files):
        if not re.search(r"(AspisHonest|AspisCompleteness|AspisRefusal|/g3[567]/)", p):
            continue
        mod = Path(p).stem
        branch_lbl = r4_ref if p in r4_set else wl_ref
        entries.append({
            "module": mod,
            "branch": branch_lbl,
            "path": p,
            "source": f"{branch_lbl}:{p}",
            "set": "(iv) completeness-G32-G37b",
            "owner": "zk-ed",
            "rule": "g37" if "/g37/" in p else ("g36" if "/g36/" in p else ("g35" if "/g35/" in p else "g32-g34")),
            "git_spec": f"{wl_ref}:{p}",
        })

    # Set (v): redirect page chain at CURRENT tip of archive/aspis/rr3-fastdec2-20261203
    rr_ref = "archive/aspis/rr3-fastdec2-20261203"
    rr_files = [l.strip() for l in git_run("ls-tree", "-r", "--name-only", rr_ref, "lean/refine").splitlines() if l.strip().endswith(".lean")]
    for p in sorted(rr_files):
        mod = Path(p).stem
        entries.append({
            "module": mod,
            "branch": f"{rr_ref}@{commits['rr3-fastdec2'][:11]}",
            "path": p,
            "source": f"{rr_ref}@{commits['rr3-fastdec2'][:11]}:{p}",
            "set": "(v) rr3-fastdec2",
            "owner": "zk-c4",
            "rule": "pageout" if "PageOut" in mod else ("page" if "Page" in mod else "rr3-chain"),
            "git_spec": f"{rr_ref}:{p}",
        })

    return entries, commits


def topo_sort_subset(nodes: set[str], deps_map: dict[str, set[str]]) -> list[str]:
    """Topological order (lowest dependencies first) on `nodes`, respecting transitive
    reachability through `deps_map` across the whole module graph."""
    # Compute reachability between nodes in `nodes` via BFS on full graph
    adj = {u: set() for u in nodes}
    indeg = {u: 0 for u in nodes}
    for u in nodes:
        # Walk dependencies of u to find all v in `nodes` that u depends on
        seen = set()
        q = deque(deps_map.get(u, ()))
        while q:
            cur = q.popleft()
            if cur in seen:
                continue
            seen.add(cur)
            if cur in nodes and cur != u:
                if u not in adj[cur]:
                    adj[cur].add(u)
                    indeg[u] += 1
            for nxt in deps_map.get(cur, ()):
                if nxt not in seen:
                    q.append(nxt)
    # Kahn's algorithm with deterministic lexicographical tie-breaking
    ready = sorted([u for u, d in indeg.items() if d == 0])
    order = []
    while ready:
        u = ready.pop(0)
        order.append(u)
        for w in sorted(adj[u]):
            indeg[w] -= 1
            if indeg[w] == 0:
                ready.append(w)
                ready.sort()
    # Any remaining (if cycle in legacy modules) appended sorted
    if len(order) < len(nodes):
        for u in sorted(nodes - set(order)):
            order.append(u)
    return order


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--changed-decls", required=True)
    ap.add_argument("--externals", required=True)
    ap.add_argument("--out-tsv", required=True)
    ap.add_argument("--out-summary", required=True)
    ap.add_argument("--out-direct-order", required=False)
    args = ap.parse_args()

    patterns = load_search_terms(Path(args.changed_decls), Path(args.externals))
    entries, commits = collect_sets()
    print(f"Collected {len(entries)} module entries across 5 sets", flush=True)

    # Batch-read all unique git_specs
    unique_specs = sorted({e["git_spec"] for e in entries})
    blobs = git_batch_read(unique_specs)
    missing = [s for s in unique_specs if s not in blobs]
    if missing:
        print(f"WARNING: {len(missing)} git specs missing (e.g. {missing[:5]})", file=sys.stderr)

    # Build global import graph (module -> imported modules) so cross-set imports
    # (e.g. Set (ii)/(iii)/(iv)/(v) importing Set (i) or Set (ii)) propagate cleanly!
    # Also compute ProverAspis cone!
    global_imports = defaultdict(set)
    entry_imports = {}
    for idx, e in enumerate(entries):
        text = blobs.get(e["git_spec"], "")
        imps = parse_imports(text)
        entry_imports[idx] = imps
        for imp in imps:
            global_imports[e["module"]].add(imp)

    # Compute reverse import map and ProverAspis cone
    rev_imports = defaultdict(set)
    for m, imps in global_imports.items():
        for imp in imps:
            rev_imports[imp].add(m)

    prover_roots = {"ProverAspis", "ProverAspis.Funs", "ProverAspis.FunsExternal", "ProverAspis.Types", "ProverAspis.TypesExternal"}
    prover_cone = set(prover_roots)
    q = deque(prover_roots)
    while q:
        cur = q.popleft()
        for nxt in rev_imports.get(cur, ()):
            if nxt not in prover_cone:
                prover_cone.add(nxt)
                q.append(nxt)
    print(f"Global ProverAspis transitive import cone size: {len(prover_cone)}", flush=True)

    # Step 1: Identify DIRECT hits per entry
    direct_hits = {}  # idx -> sorted list of matched labels
    direct_mod_names = set()
    for idx, e in enumerate(entries):
        text = blobs.get(e["git_spec"], "")
        if not text:
            continue
        in_cone = e["module"] in prover_cone
        hits = set()
        for label, rx, req_cone in patterns:
            if req_cone and not in_cone:
                continue
            if rx[0] == "OPEN":
                _, parent, leaf, rx_open, rx_leaf = rx
                if parent in text and leaf in text and rx_open.search(text) and rx_leaf.search(text):
                    hits.add(label)
            else:
                raw_term, compiled = rx
                if raw_term in text and compiled.search(text):
                    hits.add(label)
        if hits:
            direct_hits[idx] = sorted(hits)
            direct_mod_names.add(e["module"])

    # Step 2: Propagate TRANSITIVE hits via global reverse imports from all DIRECT modules
    trans_mod_names = set()
    q = deque(direct_mod_names)
    visited = set(direct_mod_names)
    while q:
        cur = q.popleft()
        for nxt in rev_imports.get(cur, ()):
            if nxt not in visited:
                visited.add(nxt)
                trans_mod_names.add(nxt)
                q.append(nxt)

    # Also compute per-entry direct / transitive classification
    # Note: a module name might appear in BOTH Set (i) and Set (ii) (e.g. w32-repaired override).
    # In each set, if that entry itself has direct_hits -> direct; else if its module imports
    # (directly or transitively) any direct module -> transitive.
    out_rows = []
    per_set = defaultdict(lambda: {"total": 0, "direct": [], "transitive": [], "direct_by_rule": defaultdict(int), "trans_by_rule": defaultdict(int)})

    for idx, e in enumerate(entries):
        s = e["set"]
        per_set[s]["total"] += 1
        if idx in direct_hits:
            status = "direct"
            which = "; ".join(direct_hits[idx])
            per_set[s]["direct"].append(e["module"])
            per_set[s]["direct_by_rule"][e["rule"]] += 1
            out_rows.append((e["module"], e["source"], s, e["owner"], status, which))
        elif e["module"] in trans_mod_names or any(imp in visited for imp in entry_imports[idx]):
            status = "transitive"
            # Name the immediate imported affected modules
            via = sorted({imp for imp in entry_imports[idx] if imp in visited})
            which = "imports: " + ", ".join(via[:8]) + (" ..." if len(via) > 8 else "")
            per_set[s]["transitive"].append(e["module"])
            per_set[s]["trans_by_rule"][e["rule"]] += 1
            out_rows.append((e["module"], e["source"], s, e["owner"], status, which))

    # Write AFFECTED-MODULES.tsv
    out_tsv = Path(args.out_tsv)
    out_tsv.parent.mkdir(parents=True, exist_ok=True)
    with out_tsv.open("w", newline="") as f:
        w = csv.writer(f, delimiter="\t")
        w.writerow(["module", "source", "set", "owner", "direct_or_transitive", "which_declarations"])
        for r in out_rows:
            w.writerow(r)

    # Dependency-ordered DIRECT lists per set (lowest first)
    summary = {"commits": commits, "sets": {}}
    for s in sorted(per_set):
        dset = set(per_set[s]["direct"])
        tset = set(per_set[s]["transitive"])
        ordered_direct = topo_sort_subset(dset, global_imports)
        summary["sets"][s] = {
            "total_scanned": per_set[s]["total"],
            "direct_count": len(per_set[s]["direct"]),
            "transitive_count": len(per_set[s]["transitive"]),
            "direct_by_rule": dict(per_set[s]["direct_by_rule"]),
            "transitive_by_rule": dict(per_set[s]["trans_by_rule"]),
            "direct_ordered_lowest_first": ordered_direct,
        }
        print(f"{s}: scanned={per_set[s]['total']} direct={len(per_set[s]['direct'])} transitive={len(per_set[s]['transitive'])} by_rule_direct={dict(per_set[s]['direct_by_rule'])}")

    Path(args.out_summary).write_text(json.dumps(summary, indent=2) + "\n")
    if args.out_direct_order:
        owner_by_set = {
            "(i) SELECTION.tsv": "zk-de",
            "(ii) pv-release-src": "zk-de",
            "(iii) cp-link": "zk-de",
            "(iv) completeness-G32-G37b": "zk-ed",
            "(v) rr3-fastdec2": "zk-c4",
        }
        with Path(args.out_direct_order).open("w", newline="") as f:
            w = csv.writer(f, delimiter="\t")
            w.writerow(["set", "owner", "rank_lowest_first", "module"])
            for s in sorted(summary["sets"]):
                for rank, mod in enumerate(summary["sets"][s]["direct_ordered_lowest_first"], 1):
                    w.writerow([s, owner_by_set.get(s, "zk-de"), rank, mod])


if __name__ == "__main__":
    main()
