#!/usr/bin/env python3
"""Generate AuditClientSeven.lean and verify every source, run receipt, and axiom report."""
from __future__ import annotations

import hashlib
from pathlib import Path
import re
import sys

here = Path(__file__).resolve().parent
previous5 = (here.parent / "clientproof5/runs.tsv").read_text().splitlines()[1:]
deps5 = [row.split("\t")[0] for row in previous5 if not row.startswith("proof5/AuditClientFive\t")]

proof6_base = """SecretPair ConstructedSecrets MonoContinuation
VectorOps Overwrite Butterfly ClientStages Evaluation Channels Stores Scatter Scatter11 Scatter21 Scatter22
Encoders FoldPack FoldEvaluation BufferShape WorkRanges FoldWork WorkerEquivalence
RoundMap AirStep RowHistory InnerStores RoundStores Position PhysicalRows PhysicalBlock
BlockAir BlockWriters AuxWriters WalkBlocks CommonBlocks TraceSchedule BlockEquations CopyClasses
SerializeRoundtrip CommitEquiv SplitEquiv IsoBase IsoPrims""".split()

modules = """SecretPair7 HonestPremises IsoBase7 IsoEngine7 IsoBatch7a IsoBatch7b MonoIso7
ClientSevenBound15 RealWithdrawalWitness""".split()

generated_theorems = [
    "V2.ClientProof.Iso7.GenThm7.AspisV2Client.f5w24_prover.SharedLoPoints.new",
    "V2.ClientProof.Iso7.GenThm7.ClientHash.AspisV2Client.f5w24_prover.commit_c1_f5",
    "V2.ClientProof.Iso7.GenThm7.ClientHash.AspisV2Client.f5w24_prover.commit_helpers",
]


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


root = Path("proof7")
src = root / "src"
names: list[str] = []
for m in modules:
    text = (src / (m + ".lean")).read_text()
    for dep in re.findall(r"^import (\S+)", text, re.M):
        if dep in modules:
            assert modules.index(dep) < modules.index(m), (m, dep)
    code = strip_comments(text)
    assert not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", code), m
    scope = None
    for line in text.splitlines():
        if line.startswith("namespace "):
            scope = line.split()[1]
        if line.startswith("theorem "):
            assert scope, (m, line)
            names.append(scope + "." + line.split()[1])
names.extend(generated_theorems)
assert names and len(set(names)) == len(names)

audit = "".join(f"import {m}\n" for m in modules) + "\nset_option pp.fullNames true\n"
audit += "".join("#print axioms " + name + "\n" for name in names)
modules.append("AuditClientSeven")
audit_file = src / "AuditClientSeven.lean"

if sys.argv[1:] == ["--generate"]:
    audit_file.write_text(audit)
    print(" ".join(modules))
    sys.exit()

if sys.argv[1:] == ["--proof6-base"]:
    print(" ".join(proof6_base))
    sys.exit()

assert audit_file.read_text() == audit
assert len(sys.argv) == 2 and re.fullmatch("[a-f0-9]{40}", sys.argv[1])
rev = sys.argv[1]

all_targets = deps5 + ["proof6/" + m for m in proof6_base] + ["proof7/" + m for m in modules]
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for target in all_targets:
    pkg, m = target.split("/", 1)
    base = Path(pkg)
    log = (base / "logs" / (m + ".log")).read_text()
    assert not re.search(r"warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:", log), (pkg, m)
    receipt = (base / "logs" / (m + ".time")).read_text().strip()
    name, code, seconds, rss, swap, sha = receipt.split("\t")
    assert name == m and code == swap == "0" and float(seconds) > 0 and int(rss) > 0, (pkg, m, receipt)
    assert sha == hashlib.sha256((base / "src" / (m + ".lean")).read_bytes()).hexdigest(), (pkg, m)
    runs.append(pkg + "/" + receipt + "\t" + rev)

audit_log = (root / "logs" / "AuditClientSeven.log").read_text()
reports = re.findall(
    r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",
    audit_log,
)
assert [n for n, _ in reports] == names, (len(names), len(reports), names[:3], reports[:3])

rows = ["theorem\taxioms"]
axiom_map: dict[str, list[str]] = {}
for name, group in reports:
    axs = sorted(x.strip() for x in group.split(",") if x.strip())
    axiom_map[name] = axs
    rows.append(name + "\t" + ", ".join(axs))

# Verify axiom reduction for V2.Coupling.Fifteen.clientSeven vs clientSix (77 -> 39)
c7 = axiom_map["V2.Coupling.Fifteen.clientSeven"]
assert len(c7) == 39, (len(c7), c7)
client_scoped = [a for a in c7 if a.startswith("AspisV2Client.")]
assert client_scoped == ["AspisV2Client.f5w24_prover.wallet_driver.Selected"], client_scoped

# Verify real withdrawal witness uses only logical axioms
rw = axiom_map["V2.ClientProof.RealWitness.realWithdrawal_honestInput"]
assert set(rw) <= {"Classical.choice", "Quot.sound", "propext"}, rw

Path("runs.tsv").write_text("\n".join(runs) + "\n")
Path("axioms.tsv").write_text("\n".join(rows) + "\n")
print(len(runs) - 1, "runs and", len(reports), "axiom reports; clientSeven axioms =", len(c7))
