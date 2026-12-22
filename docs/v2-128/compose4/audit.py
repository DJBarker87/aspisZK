"""Check the unchanged headline and collect the focused single-file results."""
from hashlib import sha256
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
compose = here.parent / "compose"
baseline = (compose / "runs.tsv").read_text().splitlines()
original = {r[0]: r[5] for r in (line.split("\t") for line in baseline[1:])}
deps = list(original)[:26] + ["compose/" + n for n in """
Batch SoundPerProof RefinementInterfaces Adapter Replay Machine Games Live Experiment
Security AuditProbe Blocks DispatchFacts""".split()] + ["b3replay/Blob", "b3replay/FixtureBlobs"]
focused = ["compose4/" + n for n in """
Isolation SoundProbe ReturnLength Entry Tape Data Caller Valid Serial Sample PoolData Encode Digests Plans Writes Custody
Dispatch Terminal Tag Handler Settlement FinalWrites Bridge Step Joint Recorded""".split()]


def digest(name):
    return sha256(Path("src", name + ".lean").read_bytes()).hexdigest()


def isolation():
    # Verify the exact inputs of the earlier Lean type and environment probe.
    for name, sha in original.items():
        if digest(name) != sha:
            raise ValueError("changed input to the earlier probe: " + name)
    pending = ["compose/Isolation"]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if name not in original or name == "compose/NonVacuity":
            raise ValueError("unexpected dependency: " + name)
        source = Path("src", name + ".lean").read_text()
        if name != "compose/Isolation" and "LivenessRow" in source:
            raise ValueError("witness row in " + name)
        for m in re.findall(r"^\s*(?:public\s+)?import\s+([\w.']+)", source, re.M):
            dep = m.replace(".", "/")
            if dep in original or dep.startswith(("compose/", "compose4/")):
                pending.append(dep)
    if not {"compose/Compose", "compose/Withdrawal", "compose/Security"} <= seen:
        raise ValueError("missing security statements")
    for name in ["v2_composed_security_pin5", "Linked.Withdrawal.security"]:
        pattern = rf"^'V2.Compose.{re.escape(name)}' depends on axioms: \[([^\]]+)\]"
        reports = re.findall(pattern, (compose / "axioms.txt").read_text(), re.M)
        if len(reports) < 2 or len(set(reports)) != 1 or "LivenessRow" in reports[0]:
            raise ValueError("missing or inconsistent earlier axiom reports for " + name)
        print(name, len(reports[0].split(",")), "axioms in the earlier Lean probe")
    print(len(seen), "staged modules in the checked import graph, no witness imports")


def collect():
    lines = [baseline[0]]
    audit = []
    for name in deps + focused:
        path = Path("logs", name)
        row = path.with_suffix(".time").read_text().strip().split("\t")
        text = path.with_suffix(".log").read_text()
        if len(row) != 6 or row[:2] != [name, "0"] or row[-1] != digest(name):
            raise ValueError("invalid timing or source digest: " + name)
        if re.search(r"sorryAx|uses .sorry.|error:|ofReduceBool|trustCompiler", text):
            raise ValueError("invalid audit: " + name)
        reports = re.findall(r"^'[^'\n]+' depends on axioms: \[[^\]]*\]", text, re.M)
        lines.append("\t".join(row + [str(len(reports))]))
        if name in focused:
            audit.extend(reports)
    for decl in ["step", "joint", "recorded", "no_short_payout", "write_calls", "sample", "acceptance", "link"]:
        if not any(r.startswith("'V2.Compose.Step3." + decl + "'") for r in audit):
            raise ValueError("missing report for " + decl)
    Path("logs/runs.tsv").write_text("\n".join(lines) + "\n")
    Path("logs/axioms.txt").write_text("\n".join(audit) + "\n")
    print(len(lines) - 1, "successful files and", len(audit), "focused axiom reports")


if __name__ == "__main__":
    if sys.argv[1:] == ["--targets"]:
        print(*deps, *focused, sep="\n")
    else:
        isolation()
        collect()
