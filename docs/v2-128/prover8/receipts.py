"""Collect successful single-target runs and every axiom report from the new modules."""
from pathlib import Path
import hashlib
import re

modules = """compose/Prover Contracts8 Range8 Encoding8 Blocks8 Record8 Statement8 Inputs8 Seeds8
Draw8 Material8 Expansion8 Fill8 Balance8 Padding8 Plugin8 Bounds8 Receipt8 Link8 Build8
Geometry8 Horner8 Suffix8 Terminal8 Pair8 Leaf8 WireBase8 Order8 Log8 Wire8 Replay8 Core8 End8""".split()


def collect():
    deps = [Path(line.split()[1]).stem for line in Path("deps.sha256").read_text().splitlines()]
    runs = ["module\texit\twall_s\trss_kib\tswap\tsource_sha256"]
    checks = ["module\tdeclaration\taxioms"]
    for name in deps+modules:
        src = Path("src",name+".lean").read_bytes()
        row = Path("logs",name+".time").read_text().strip()
        fields = row.split("\t")
        if len(fields)!=6 or fields[:2]!=[name,"0"] or fields[4]!="0":
            raise ValueError(f"unsuccessful run for {name}")
        if fields[5]!=hashlib.sha256(src).hexdigest():
            raise ValueError(f"source changed in {name}")
        runs.append(row)
        log = Path("logs",name+".log").read_text()
        if re.search(r"sorryAx|uses .sorry.|: error|Lean.ofReduceBool|Lean.trustCompiler",log):
            raise ValueError(f"failed check in {name}")
        expected = re.findall(r"^#print axioms (\S+)", src.decode(), re.M)
        results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
        if not expected and name in deps and not results:
            continue
        if not expected or len(expected)!=len(results):
            raise ValueError(f"missing report in {name}")
        for key,(decl,axioms) in zip(expected,results,strict=True):
            if not decl.endswith("."+key):
                raise ValueError(f"expected {key}, got {decl}")
            deps_used = sorted(a.strip() for a in axioms.split(","))
            if decl in ("V2.Prover8.Witness.encode","V2.Prover8.reference_ok") and \
                    set(deps_used)-{"Classical.choice","propext","Quot.sound"}:
                raise ValueError(f"unexpected axiom in {decl}")
            checks.append("\t".join([name,decl,",".join(deps_used)]))
    Path("logs/runs.tsv").write_text("\n".join(runs)+"\n")
    Path("logs/axioms.tsv").write_text("\n".join(checks)+"\n")


if __name__ == "__main__":
    collect()
