"""Cross-check the public theorem links, package selections and release receipts."""
import csv
import hashlib
import re
import argparse
from pathlib import Path

import build_manifest as manifest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
RELEASE = HERE.parent / "release1"
RESULT = RELEASE / "results-main"


def rows(path):
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def axioms(path):
    result = {}
    for line in path.read_text().splitlines():
        name, _, names = line.partition("\t")
        if name != "theorem":
            require(name not in result, f"Duplicate audit entry for {name}")
            result[name] = {a.strip() for a in names.split(",") if a.strip()}
    return result


def check_audits():
    ref = axioms(HERE.parent / "auditfix/axioms-pin6.tsv")
    expected = set.union(*ref.values())
    require(len(ref) == 49 and len(expected) == 86, "Unexpected reference size")
    require(sorted(expected) == (RESULT / "axioms-union.tsv").read_text().splitlines(),
            "Axiom union differs from auditfix")
    audited = {}
    for name in ("audit10", "unify10", "audit11", "keys"):
        for decl, deps in axioms(RESULT / f"axioms-{name}.tsv").items():
            require(audited.setdefault(decl, deps) == deps, f"Conflicting audits for {decl}")
    require(len(audited) == 181 and ref.items() <= audited.items(), "Reference audit mismatch")
    extra = axioms(RESULT / "headlines.tsv")
    for decl in audited.keys() & extra.keys():
        require(audited[decl] == extra[decl], f"Focused audit mismatch for {decl}")
    for table in (audited, extra):
        require(set.union(*table.values()) == expected, "Unexpected axiom set")
    commands = []
    for name in ("Base", "Arith", "Joint"):
        src = (RELEASE / f"Audit{name}.lean").read_text()
        commands.extend(re.findall(r"^#print axioms (\S+)$", src, re.M))
    require(sorted(commands) == sorted(extra), "Focused audit declaration mismatch")
    pin8 = {}
    for r in rows(HERE / "axioms-pin8.tsv"):
        require(r["theorem"] not in pin8, f"Duplicate PIN-8 audit entry for {r['theorem']}")
        pin8[r["theorem"]] = {a.strip() for a in r["axioms"].split(",") if a.strip()}
    require(len(pin8) == 228 and set.union(*pin8.values()) == expected, "PIN-8 axiom audit mismatch")
    require(ref.items() <= pin8.items() and audited.items() <= pin8.items(), "PIN-8 reference mismatch")
    pin9 = {}
    for r in rows(HERE / "axioms-pin9.tsv"):
        require(r["theorem"] not in pin9, f"Duplicate PIN-9 audit entry for {r['theorem']}")
        pin9[r["theorem"]] = {a.strip() for a in r["axioms"].split(",") if a.strip()}
    require(len(pin9) == 236 and set.union(*pin9.values()) == expected, "PIN-9 axiom audit mismatch")
    require(ref.items() <= pin9.items() and audited.items() <= pin9.items(), "PIN-9 reference mismatch")
    pin10 = {}
    for r in rows(HERE.parent / "pin10rc/receipts/axioms-pin10.tsv"):
        require(r["theorem"] not in pin10, f"Duplicate PIN-10 audit entry for {r['theorem']}")
        pin10[r["theorem"]] = {a.strip() for a in r["axioms"].split(",") if a.strip()}
    require(len(pin10) == 283 and set.union(*pin10.values()) == expected, "PIN-10 axiom audit mismatch")
    require(ref.items() <= pin10.items() and audited.items() <= pin10.items(), "PIN-10 reference mismatch")
    for decl in pin9.keys() & pin10.keys():
        require(pin9[decl] == pin10[decl], f"PIN-10 shared axiom mismatch for {decl}")
    print(f"{len(ref)} reference rows, {len(audited)} base replay declarations, "
          f"{len(extra)} focused declarations, {len(pin8)} PIN-8, {len(pin9)} PIN-9 and {len(pin10)} PIN-10 audited declarations, {len(expected)} names")
    return extra, pin9 | pin10


def check_links(headlines, focused, pin9):
    by_source = {}
    for r in headlines:
        key = (ROOT / r["source_path"]).resolve().as_posix()
        by_source.setdefault(key, {})[r["declaration"].split(".")[-1]] = r["declaration"]
    for hfile in ("HEADLINES-PIN8.tsv", "HEADLINES-PIN9.tsv"):
        for r in rows(HERE / hfile):
            key = (ROOT / r["source_path"]).resolve().as_posix()
            by_source.setdefault(key, {})[r["declaration"].split(".")[-1]] = r["declaration"]
    # Register PIN-10 ported Lean files whose declarations appear in axioms-pin10.tsv
    pin10_ports = {
        "proofs/v2/vercrate/lean/nkrefine/Pin9VerifierArith.lean": [
            "V2.NKRefine.Pin9VerifierArith.eq_pin9_red_u64",
            "V2.NKRefine.Pin9VerifierArith.red1_eq_of_lt",
        ],
        "proofs/v2/pin10rc/lean/nkrefine/PoolCodeNK.lean": [
            "V2.NKRefine.PoolCode.cross_crate_binding_24_pin8_pool_eq",
            "V2.NKRefine.PoolCode.starkFailure_code_le",
            "V2.NKRefine.PoolCode.physicalCustody_code",
        ],
    }
    for rel, decls in pin10_ports.items():
        key = (ROOT / rel).resolve().as_posix()
        for d in decls:
            by_source.setdefault(key, {})[d.split(".")[-1]] = d
    allowed = set(focused) | set(pin9)
    for doc in ("README.md", "REVIEWERS.md", "TRUST.md", "docs/COVERAGE.md"):
        page = ROOT / doc
        for target, start, end in re.findall(r"\]\(([^)]+?\.lean)#L(\d+)(?:-L(\d+))?\)", page.read_text()):
            path = (page.parent / target).resolve()
            lines = path.read_text().splitlines()[int(start)-1:int(end or start)]
            for short in re.findall(r"^(?:theorem|lemma) (\w+)", "\n".join(lines), re.M):
                decl = by_source.get(str(path), {}).get(short)
                require(decl in allowed, f"{doc}: missing audit or headline for {target} {short}")


def selection(headlines, focused):
    compiled = {r["module"]: r for r in rows(HERE / "SELECTION-V2.tsv") if r["order"] != "0"}
    receipts = rows(RESULT / "runs-release1.tsv")
    require(len(receipts) == 2788, "Unexpected receipt count")
    for r in receipts:
        require(r["exit"] == r["swap"] == "0", f"Failed receipt for {r['module']}")
    output = ["package\tmodule\tdeclaration\tsource_path\tsource_sha256\tstaged_sha256"]
    for r in headlines:
        mod, decl = r["module"], r["declaration"]
        if decl not in focused and r["group"] not in manifest.CONE_LANE_GROUPS:
            continue
        digest = hashlib.sha256((ROOT / r["source_path"]).read_bytes()).hexdigest()
        if mod in ("BCHLink.Proximity", "BCHLink.Soundness"):
            package, staged = "BCHLINK_LIB", compiled[mod]["sha256"]
        else:
            hits = [x for x in receipts if x["module"] == mod]
            require(len(hits) == 1, f"Expected one release receipt for {mod}")
            package, staged = hits[0]["package"], hits[0]["source_sha256"]
        if decl in focused:
            require(staged == compiled.get(mod, {}).get("sha256", digest),
                    f"Staged hash mismatch for {mod}")
        output.append("\t".join([package, mod, decl, r["source_path"], digest, staged]))
    return "\n".join(output) + "\n"


def check_logs(directory, focused):
    actual = {}
    for name in ("Base", "Arith", "Joint"):
        log = (directory / f"Audit{name}.log").read_text()
        for decl, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log):
            require(decl not in actual, f"Duplicate audit output for {decl}")
            actual[decl] = {x.strip() for x in deps.split(",") if x.strip()}
    require(actual == focused, "Lean output differs from the focused headline audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate SELECTION-RELEASE.tsv")
    parser.add_argument("--logs", type=Path, help="compare three fresh Lean logs with the recorded sets")
    args = parser.parse_args()
    headlines = manifest.load_headlines()
    focused, pin9 = check_audits()
    require(focused.keys() <= {r["declaration"] for r in headlines}, "Missing focused headline")
    check_links(headlines, focused, pin9)
    data = selection(headlines, focused)
    output = HERE / "SELECTION-RELEASE.tsv"
    if args.logs:
        check_logs(args.logs, focused)
    if args.write:
        output.write_text(data)
    require(output.read_text() == data, "SELECTION-RELEASE.tsv differs from release receipts")
    print(f"{len(headlines)} headlines, {len(data.splitlines())-1} release selection rows")


if __name__ == "__main__":
    main()
