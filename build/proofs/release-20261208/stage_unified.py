#!/usr/bin/env python3
"""Stage the release replay of the unified tree into ONE new empty directory, in the pin3 plan format read by
replay_walk_pin3.py and extend_replay_pin3.py.

usage: stage_unified.py --tree <checkout or export of the final commit> --commit <sha> --env default|quick --out <new dir>

The module set is the effective selection of build/proofs/selection:
  SELECTION.tsv, then SELECTION-RELEASE-DELTA.tsv, SELECTION-PINSTEP-CHANGES.tsv, SELECTION-COMPLETENESS-DELTA.tsv and
  SELECTION-PQ-CHANGES.tsv (new tip paths) replace or add rows by module; SELECTION-PINREPAIR-CHANGES.tsv updates hashes;
  for --env quick, SELECTION-QUICK.tsv and SELECTION-QUICK-REDIRECT-SUPPORT.tsv replace or add rows, and the module set
  is the import closure of the quick headlines and the support rows.
Every staged file must have its recorded sha256; every import must resolve inside the set or to a library root; the
import graph must be acyclic. Writes src/, plan.json (format pin3), SELECTION.effective.tsv, .format, STAGED.sha256.
"""
import argparse, csv, hashlib, json, os, pathlib, re, sys

LIB = {"Aeneas", "AeneasMeta", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "Lean", "Std", "Init", "ProofWidgets",
       "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
IMPORT_RE = re.compile(r"^\s*(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.']+)", re.M)
EXTRA = {"AspisFormal.CircleFibreRoots": ["-DmaxRecDepth=20000"], "R0P.CircleSampler": ["-DmaxHeartbeats=1000000"]}


def strip_comments(t):
    t = re.sub(r"/-.*?-/", "", t, flags=re.S)
    return re.sub(r"--[^\n]*", "", t)


def imports(text):
    head = []
    for line in strip_comments(text).split("\n"):
        s = line.strip()
        if not s:
            continue
        if re.match(r"(?:public\s+|private\s+|meta\s+)*import\s", s) or s.startswith(("prelude", "module")):
            head.append(s)
            continue
        break
    return IMPORT_RE.findall("\n".join(head))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tree", required=True); ap.add_argument("--commit", required=True)
    ap.add_argument("--env", choices=["default", "quick", "single"], required=True)
    ap.add_argument("--effective", help="read the module set from this committed effective selection (module, rule, ..., sha256, from, tip_path) instead of the change tables"); ap.add_argument("--out", required=True)
    ap.add_argument("--drop-prefix", action="append", default=[], help="single only: drop modules under this path prefix unless a module outside it imports them (transitively)")
    a = ap.parse_args()
    T, O = pathlib.Path(a.tree), pathlib.Path(a.out)
    if O.exists() and any(O.iterdir()):
        sys.exit("ERROR: output directory not empty")
    S = T / "build/proofs/selection"
    rows = lambda f: list(csv.DictReader(open(S / f), delimiter="\t")) if (S / f).exists() else []
    if a.effective:
        e = {r["module"]: dict(r) for r in csv.DictReader(open(T / a.effective), delimiter="\t")}
        a.env = "effective"
    else:
        e = {r["module"]: dict(r) for r in rows("SELECTION.tsv")}
    for f in (() if a.effective else ("SELECTION-RELEASE-DELTA.tsv", "SELECTION-PINSTEP-CHANGES.tsv", "SELECTION-COMPLETENESS-DELTA.tsv",
              "SELECTION-COMPLETENESS-LINK.tsv")):
        for r in rows(f):
            e[r["module"]] = dict(r)
    for r in ([] if a.effective else rows("SELECTION-PQ-CHANGES.tsv")):
        d = dict(e.get(r["module"], {}))
        d.update(module=r["module"], rule=r["rule"], sha256=r["new_sha256"], tip_path=r["new_tip_path"], **{"from": "pq-notes"})
        e[r["module"]] = d
    for r in ([] if a.effective else rows("SELECTION-PINREPAIR-CHANGES.tsv")):
        if r["module"] in e and e[r["module"]]["tip_path"] == r["tip_path"]:
            e[r["module"]]["sha256"] = r["new_sha256"]
    roots = None
    edef = {m: dict(r) for m, r in e.items()}
    if a.env in ("quick", "single"):
        q = rows("SELECTION-QUICK.tsv") + rows("SELECTION-QUICK-REDIRECT-SUPPORT.tsv") + rows("SELECTION-QUICK-REDIRECT-PAGE.tsv")
        for r in q:
            e[r["module"]] = dict(r)
        roots = [h["module"] for h in rows("HEADLINES.tsv") if h["environment"] == "quick"] + [r["module"] for r in rows("SELECTION-QUICK-REDIRECT-SUPPORT.tsv") + rows("SELECTION-QUICK-REDIRECT-PAGE.tsv")]
    src, deps, bad = {}, {}, []
    for m, r in e.items():
        p = T / r["tip_path"]
        if not p.is_file():
            bad.append(f"missing {m} {r['tip_path']}"); continue
        b = p.read_bytes()
        if hashlib.sha256(b).hexdigest() != r["sha256"]:
            bad.append(f"sha256 {m} {r['tip_path']}"); continue
        src[m] = b
        deps[m] = [i for i in imports(b.decode("utf-8", "replace")) if i.split(".")[0] not in LIB]
    if bad:
        sys.exit("ERROR:\n" + "\n".join(bad[:50]) + f"\n({len(bad)} problems)")
    if roots is not None:
        keep, todo = set(), list(roots)
        while todo:
            m = todo.pop()
            if m in keep:
                continue
            if m not in e:
                sys.exit(f"ERROR: quick root or import {m} not in the selection")
            keep.add(m); todo += deps[m]
        e = {m: e[m] for m in keep}
    if a.env == "single":
        # one environment (owner 8 Dec 2026: keep quick, retire default): the quick closure, plus every default-only
        # module whose default import closure reaches no module that the quick tables replaced; plus
        # SELECTION-QUICK-COMPLETENESS.tsv rows (forced in) when present.
        full = {}
        for m, r in edef.items():
            p = T / r["tip_path"]
            full[m] = [i for i in imports(p.read_text("utf-8", "replace")) if i.split(".")[0] not in LIB] if p.is_file() else []
        replaced = {m for m in edef if m in src and (edef[m]["tip_path"], edef[m]["sha256"]) != (e.get(m, edef[m])["tip_path"], e.get(m, edef[m])["sha256"])}
        replaced |= {m for m, r in edef.items() if m in e and (r["tip_path"], r["sha256"]) != (e[m]["tip_path"], e[m]["sha256"])}
        memo = {}
        def taint(m):
            if m in memo: return memo[m]
            memo[m] = False
            memo[m] = m in replaced or any(taint(d) for d in full.get(m, []))
            return memo[m]
        dropped = sorted(m for m in edef if m not in e and taint(m))
        for m in edef:
            if m not in e and not taint(m):
                e[m] = edef[m]
                b = (T / edef[m]["tip_path"]).read_bytes()
                if hashlib.sha256(b).hexdigest() != edef[m]["sha256"]:
                    sys.exit(f"ERROR: sha256 {m}")
                src[m] = b; deps[m] = full[m]
        for r in rows("SELECTION-QUICK-COMPLETENESS.tsv"):
            e[r["module"]] = dict(r)
            b = (T / r["tip_path"]).read_bytes()
            if hashlib.sha256(b).hexdigest() != r["sha256"]:
                sys.exit(f"ERROR: sha256 {r['module']}")
            src[r["module"]] = b; deps[r["module"]] = [i for i in imports(b.decode("utf-8", "replace")) if i.split(".")[0] not in LIB]
        for pre in a.drop_prefix:
            inside = {m for m in e if e[m]["tip_path"].startswith(pre)}
            need, st = set(), [d for m in e if m not in inside for d in deps[m] if d in inside]
            while st:
                x = st.pop()
                if x in need: continue
                need.add(x); st += [d for d in deps[x] if d in inside]
            gone = sorted(inside - need)
            for m in gone: del e[m]
            print(f"single: --drop-prefix {pre}: {len(gone)} dropped, {len(need)} kept (imported from outside)")
            dropped += gone
        O.mkdir(parents=True, exist_ok=True)
        (O / "DROPPED-DEFAULT-ONLY.txt").write_text("".join(f"{m}\t{edef[m]['tip_path']}\n" for m in dropped))
        print(f"single: {len(dropped)} default-only modules dropped (reach the default prover translation)")
    unres = sorted({(m, i) for m in e for i in deps[m] if i not in e})
    if unres:
        sys.exit("ERROR: unresolved imports " + str(unres[:20]))
    # acyclicity (Kahn)
    indeg = {m: 0 for m in e}; rev = {m: [] for m in e}
    for m in e:
        for d in deps[m]:
            indeg[m] += 1; rev[d].append(m)
    order, ready = [], sorted(m for m in e if indeg[m] == 0)
    while ready:
        m = ready.pop(); order.append(m)
        for x in rev[m]:
            indeg[x] -= 1
            if indeg[x] == 0:
                ready.append(x)
    if len(order) != len(e):
        sys.exit("ERROR: import cycle")
    O.mkdir(parents=True, exist_ok=True)
    staged = []
    for m in e:
        p = O / "src" / (m.replace(".", "/") + ".lean")
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(src[m])
        staged.append(f"{hashlib.sha256(src[m]).hexdigest()}  src/{m.replace('.', '/')}.lean")
    mods = {m: {"lane": e[m].get("rule", ""), "branch": e[m].get("from", ""), "commit": a.commit, "path": e[m]["tip_path"],
                "sha256": e[m]["sha256"], "deps": sorted(set(deps[m])), "extra": EXTRA.get(m, []), "rebuild": True}
            for m in sorted(e)}
    sel = O / "SELECTION.effective.tsv"
    with open(sel, "w") as f:
        f.write("module\trule\tsource_path\tcommit\tsha256\tfrom\ttip_path\n")
        for m in sorted(e):
            r = e[m]
            f.write("\t".join([m, r.get("rule", ""), r["tip_path"], a.commit, r["sha256"], r.get("from", ""), r["tip_path"]]) + "\n")
    plan = {"format": "pin3", "provisional": False, "selection_file": str(sel),
            "selection_sha256": hashlib.sha256(sel.read_bytes()).hexdigest(), "module_count": len(mods), "modules": mods}
    (O / "plan.json").write_text(json.dumps(plan, indent=1) + "\n")
    (O / ".format").write_text("pin3\n")
    (O / "STAGED.sha256").write_text("\n".join(sorted(staged)) + "\n")
    print(f"staged {a.env}: {len(mods)} modules, acyclic, all hashes and imports OK -> {O}")


if __name__ == "__main__":
    main()
