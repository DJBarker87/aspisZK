"""Collect the successful dependency closure, in build order, and check every axiom report."""
from hashlib import sha256
from pathlib import Path
import re

old = """TraceNoisePin5 CopyHelperPin5 CopyHelperRefine5 ErrorSurface5 Checkpoints6 AttemptRefine5
Prover4Base PublicBytesRefine MaskMaterialRefine MerkleTreeRefine MultiproofRefine CircleOrderAndSimd
BlockDomainRefine CommitC1C2Refine FastDomainRefine CommitFoldedAndOpenRefine TranscriptAndOodRefine
AttemptFacts6 SumcheckRefine SumcheckDriverRefine OpeningAndFoldRefine RankGuardsRefine HidingElimRefine
HidingRankLoop6 HidingRankRefine CommitHelpersRefine HonestSum6 WireAssemblyPart1 WireAssemblyRefine
AttemptComposeRefine Prover5End Noise7 Withdrawal7 Evaluation7 Contracts7 Retry7 Recovered7 Checkpoint7
Seeds7 End7 compose/Prover Contracts8 Range8 Encoding8 Horner8 Suffix8 Terminal8 WireBase8 Order8 Log8
Wire8 Replay8""".split()
new = """Contracts9 Counter9 Bounds9 Receipt9 Recording9 Derivation9 Statement9 Seeds9 Draw9
Material9 Expansion9 Fill9 Balance9 Padding9 Build9 Geometry9 Generalise9 Trees9 Prefix9 Opening9
Attempt9 Validate9 Arithmetic9 Dense9 Selectors9 Inversion9 Copy9 Semantic9 Layers9 Quad9 Total9
Match9 Front9 Sum9 Paths9 Bridge9 Withdrawal9 Replay9 Final9 Certificate9 End9 Table9 Events9
Reached9 Special9""".split()


def collect():
    runs = ["module\texit\twall_s\trss_kib\tswap\tsource_sha256"]
    reports = ["module\tdeclaration\taxioms"]
    seen = set()
    for name in old + new:
        source = Path("src",name+".lean").read_bytes()
        row = Path("logs",name+".time").read_text().strip()
        columns = row.split("\t")
        if len(columns)!=6 or columns[:2]!=[name,"0"] or columns[4]!="0":
            raise ValueError(f"invalid run {name}")
        if columns[5]!=sha256(source).hexdigest():
            raise ValueError(f"source mismatch {name}")
        text = source.decode()
        for mod in re.findall(r"^import (\S+)",text,re.M):
            mod = mod.replace(".","/")
            if mod in old+new and mod not in seen:
                raise ValueError(f"out of order {mod} before {name}")
        log = Path("logs",name+".log").read_text()
        if re.search(r"sorryAx|uses .sorry.|: error|Lean.ofReduceBool|Lean.trustCompiler",log):
            raise ValueError(f"failed check in {name}")
        expected = re.findall(r"^#print axioms (\S+)",text,re.M)
        results = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
        if len(expected)!=len(results):
            raise ValueError(f"{name} expected {len(expected)} reports, got {len(results)}")
        for key,(decl,axes) in zip(expected,results,strict=True):
            if not (decl==key or decl.endswith("."+key)):
                raise ValueError(f"expected {key}, got {decl}")
            deps = sorted(a.strip() for a in axes.split(","))
            if decl in ("V2.Prover9.consistent_log","V2.Prover8.Term.withdrawal_terminal",
                        "V2.Prover9.Events.contains","V2.Prover9.final_bytes"):
                if set(deps)-{"Classical.choice","propext","Quot.sound"}:
                    raise ValueError(decl)
            reports.append("\t".join([name,decl,",".join(deps)]))
        runs.append(row)
        seen.add(name)
    Path("logs/runs.tsv").write_text("\n".join(runs)+"\n")
    Path("logs/axioms.tsv").write_text("\n".join(reports)+"\n")


if __name__ == "__main__":
    collect()
