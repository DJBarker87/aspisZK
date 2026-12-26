"""Collect per-file measurements, checking the exact inputs of each successful job."""
import hashlib
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
pool = """AspisV2Pool/TypesExternal AspisV2Pool/Types AspisV2Pool/FunsExternal AspisV2Pool/Funs
funds2/RuntimeRows24 funds2/MarkerUniqueness24 funds2/VaultCustody24 funds5/Outer funds5/Handlers""".split()
pool += ["f10/" + n for n in """Dispatch Calls Adapter Writes Readback Custody Effects Genesis
Links Processor Sequence Joint Occupancy Canonical Bytes Withdrawal Projection""".split()]
prover = """CopyHelperRefine5 ErrorSurface5 Checkpoints6 AttemptRefine5 Prover4Base
PublicBytesRefine MaskMaterialRefine MerkleTreeRefine MultiproofRefine CircleOrderAndSimd
BlockDomainRefine CommitC1C2Refine FastDomainRefine CommitFoldedAndOpenRefine
TranscriptAndOodRefine AttemptFacts6 SumcheckRefine SumcheckDriverRefine OpeningAndFoldRefine
RankGuardsRefine HidingElimRefine HidingRankLoop6 HidingRankRefine CommitHelpersRefine
HonestSum6 WireAssemblyPart1 WireAssemblyRefine AttemptComposeRefine Prover5End
Noise7 Withdrawal7 Contracts7 Retry7 Recovered7 Checkpoint7 Seeds7 Evaluation7 End7""".split()
composition = ["compose/" + n for n in """Batch SoundPerProof RefinementInterfaces Adapter
Replay Machine Games Live Experiment Security Inventory Prover AuditProbe Compose
Blocks Serial Linked Withdrawal Isolation Visible DispatchFacts NonVacuity""".split()]
targets = pool + prover + composition


def source_digest(name):
    return hashlib.sha256(Path("src", name + ".lean").read_bytes()).hexdigest()


def collect(reuse_prover=False):
    runs = ["module\texit\twall_s\tmaxrss_kib\tswaps\tsource_sha256\taxiom_reports"]
    audit = []
    if reuse_prover:
        previous = (here / "runs.tsv").read_text().splitlines()[1:]
        cached = {line.split("\t")[0]: line for line in previous}
    for name in targets:
        if reuse_prover and name in prover:
            row = cached[name].split("\t")
            if len(row) != 7 or row[1] != "0" or row[5] != source_digest(name):
                raise ValueError("stale prover receipt for " + name)
            runs.append(cached[name])
            continue
        path = Path("logs", name)
        line = path.with_suffix(".time").read_text().strip()
        row = line.split("\t")
        log = path.with_suffix(".log").read_text()
        if len(row) != 6 or row[:2] != [name, "0"] or row[-1] != source_digest(name):
            raise ValueError("missing or stale result for " + name)
        if re.search(r"sorryAx|uses .sorry.|error:|ofReduceBool|trustCompiler", log):
            raise ValueError("invalid proof log for " + name)
        reports = re.findall(r"^'[^'\n]+' depends on axioms: \[[^\]]*\]", log, re.M)
        runs.append(line + "\t" + str(len(reports)))
        if name in composition:
            audit.extend(reports)
    for name in ["v2_composed_security_pin5", "v2_compose_joint_instance", "prover_checked",
                 "verifier_checked", "Linked.serial_eq", "Linked.charged_pair", "Linked.validated",
                 "Linked.Withdrawal.security", "Linked.Withdrawal.joint_withdrawal"]:
        if not any(x.startswith("'V2.Compose." + name + "'") for x in audit):
            raise ValueError("missing axiom audit for " + name)
    Path("logs/runs.tsv").write_text("\n".join(runs) + "\n")
    Path("logs/axioms.txt").write_text("\n".join(audit) + "\n")


if __name__ == "__main__":
    if sys.argv[1:] == ["--sources"]:
        rows = (here / "runs.tsv").read_text().splitlines()[1:]
        expected = {r.split("\t")[0]: r.split("\t")[5] for r in rows}
        if targets != list(expected):
            raise ValueError("changed target list")
        for name in targets:
            if source_digest(name) != expected[name]:
                raise ValueError("source digest changed for " + name)
    elif sys.argv[1:] == ["--reuse-prover"]:
        collect(reuse_prover=True)
    elif len(sys.argv) == 1:
        collect()
    else:
        raise SystemExit("usage: receipts.py [--sources|--reuse-prover]")
