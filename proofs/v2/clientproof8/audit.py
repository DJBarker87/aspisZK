#!/usr/bin/env python3
"""Generate AuditClientEight.lean and AuditComposeEight.lean and verify every source,
run receipt, and axiom report."""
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

# Client-to-model / coupling15 (`B12*`) chain
client_modules = """BitReversalCore8 SecretPair7 BitReversal8 HonestPremises8 IsoBase8 IsoEngine8
IsoBatch8a IsoBatch8b MonoIso8 ClientEightBound15 Rollback8 RealWithdrawalWitness8""".split()

# compose.Experiment / AttemptComposeRefine (`Priv3`) chain
compose_modules = """BitReversalCore8 Coupling8 Obligations8""".split()

all_non_audit = """BitReversalCore8 SecretPair7 BitReversal8 HonestPremises8 IsoBase8 IsoEngine8
IsoBatch8a IsoBatch8b MonoIso8 ClientEightBound15 Rollback8 RealWithdrawalWitness8
Coupling8 Obligations8""".split()

generated_theorems = [
    "V2.ClientProof.Iso8.GenThm8.AspisV2Client.f5w24_prover.SharedLoPoints.new",
    "V2.ClientProof.Iso8.GenThm8.ClientHash.AspisV2Client.f5w24_prover.commit_c1_f5",
    "V2.ClientProof.Iso8.GenThm8.ClientHash.AspisV2Client.f5w24_prover.commit_helpers",
]


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def collect_theorems(src: Path, mods: list[str]) -> list[str]:
    out: list[str] = []
    for m in mods:
        text = (src / (m + ".lean")).read_text()
        for dep in re.findall(r"^import (\S+)", text, re.M):
            if dep in mods:
                assert mods.index(dep) < mods.index(m), (m, dep)
        code = strip_comments(text)
        assert not re.search(r"\b(sorry|admit|axiom|opaque|native_decide|unsafe)\b", code), m
        scope = None
        for line in text.splitlines():
            if line.startswith("namespace "):
                scope = line.split()[1]
            if line.startswith("theorem "):
                assert scope, (m, line)
                out.append(scope + "." + line.split()[1])
    return out


root = Path("proof8")
src = root / "src"

client_names = collect_theorems(src, client_modules) + generated_theorems
compose_only_mods = [m for m in compose_modules if m != "BitReversalCore8"]
compose_names = collect_theorems(src, compose_only_mods)
all_names = client_names + compose_names
assert all_names and len(set(all_names)) == len(all_names)

audit_client = "".join(f"import {m}\n" for m in client_modules) + "\nset_option pp.fullNames true\n"
audit_client += "".join("#print axioms " + name + "\n" for name in client_names)

audit_compose = "".join(f"import {m}\n" for m in compose_modules) + "\nset_option pp.fullNames true\n"
audit_compose += "".join("#print axioms " + name + "\n" for name in compose_names)

audit_client_file = src / "AuditClientEight.lean"
audit_compose_file = src / "AuditComposeEight.lean"
modules = all_non_audit + ["AuditClientEight", "AuditComposeEight"]

if sys.argv[1:] == ["--generate"]:
    audit_client_file.write_text(audit_client)
    audit_compose_file.write_text(audit_compose)
    print(" ".join(modules))
    sys.exit()

if sys.argv[1:] == ["--client-targets"]:
    print(" ".join(client_modules + ["AuditClientEight"]))
    sys.exit()

if sys.argv[1:] == ["--compose-targets"]:
    print(" ".join(compose_only_mods + ["AuditComposeEight"]))
    sys.exit()

if sys.argv[1:] == ["--proof6-base"]:
    print(" ".join(proof6_base))
    sys.exit()

assert audit_client_file.read_text() == audit_client
assert audit_compose_file.read_text() == audit_compose
assert len(sys.argv) == 2 and re.fullmatch("[a-f0-9]{40}", sys.argv[1])
rev = sys.argv[1]

ext_targets = [
    "ext8/AspisV2/TypesExternal", "ext8/AspisV2/Types", "ext8/AspisV2/FunsExternal", "ext8/AspisV2/Funs",
    "ext8/AspisV2Prover/TypesExternal", "ext8/AspisV2Prover/Types", "ext8/AspisV2Prover/FunsExternal", "ext8/AspisV2Prover/Funs",
]
all_targets = ext_targets + deps5 + ["proof6/" + m for m in proof6_base] + ["proof8/" + m for m in modules]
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

pat = r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
reports_client = re.findall(pat, (root / "logs" / "AuditClientEight.log").read_text())
reports_compose = re.findall(pat, (root / "logs" / "AuditComposeEight.log").read_text())
assert [n for n, _ in reports_client] == client_names, (len(client_names), len(reports_client))
assert [n for n, _ in reports_compose] == compose_names, (len(compose_names), len(reports_compose))
reports = reports_client + reports_compose

rows = ["theorem\taxioms"]
axiom_map: dict[str, list[str]] = {}
for name, group in reports:
    axs = sorted(x.strip() for x in group.split(",") if x.strip())
    axiom_map[name] = axs
    rows.append(name + "\t" + ", ".join(axs))

# Verify axiom reduction for V2.Coupling.Fifteen.clientEight vs clientSeven (39 -> 36)
c8 = axiom_map["V2.Coupling.Fifteen.clientEight"]
assert len(c8) == 36, (len(c8), c8)
for dropped in ("core.num.U32.reverse_bits", "core.num.U8.reverse_bits", "core.result.Result.is_err"):
    assert dropped not in c8, (dropped, c8)
client_scoped = [a for a in c8 if a.startswith("AspisV2Client.")]
assert client_scoped == ["AspisV2Client.f5w24_prover.wallet_driver.Selected"], client_scoped

# Verify zero external axioms on bit-reversal, Result.is_err, rank-guard, rollback, and withdrawal witness theorems
std_only = {"Classical.choice", "Quot.sound", "propext"}
for pure_thm in (
    "V2.ClientProof.reverseBitsBv_involutive",
    "V2.ClientProof.u8_reverse_bits_involutive",
    "V2.ClientProof.u32_reverse_bits_involutive",
    "V2.ClientProof.reverse_bits_involutive_on_used_ranges",
    "V2.ClientProof.reverse_bits_spot_checks",
    "V2.ClientProof.reverseBitsBv_toNat_eq_rev",
    "V2.ClientProof.u8_reverse_bits_eq_rev",
    "V2.ClientProof.u32_reverse_bits_eq_rev",
    "V2.ClientProof.result_is_err_eq",
    "V2.ClientProof.bitReversalTotal_proved",
    "V2.ClientProof.Iso8.rel_result_is_err",
    "V2.ClientProof.Iso8.rel_u32_reverse_bits",
    "V2.ClientProof.Iso8.rel_u8_reverse_bits",
    "V2.ClientProof.Rollback8.runtime_reads_within_rMax",
    "V2.ClientProof.RealWitness.realWithdrawal_honestInput",
    "V2.ClientProof.Obligations8.resultIsErrSpec_proved",
    "V2.ClientProof.Obligations8.u8ReverseBitsExactSpec_proved",
    "V2.ClientProof.Obligations8.u32ReverseBitsExactSpec_proved",
    "V2.ClientProof.Obligations8.columns_passes_iff_freeColTraceRank",
    "V2.ClientProof.Obligations8.rank12_iff_columns_passes",
    "V2.ClientProof.Obligations8.hiding_rank_f5_matches_joint",
    "V2.ClientProof.Obligations8.trace_guard_w24_matches_rank12",
):
    assert set(axiom_map[pure_thm]) <= std_only, (pure_thm, axiom_map[pure_thm])

# Coupling8 theorems depend only on standard axioms plus the 4 Solana account types in `Experiment`
exp_types = {"solana_pubkey.Pubkey", "alloc.rc.Rc", "core.cell.Ref", "core.cell.RefCell"}
for exp_thm in (
    "V2.ClientProof.Coupling8.asksOfSublist",
    "V2.ClientProof.Coupling8.privacyOfMarginalAsks",
):
    assert set(axiom_map[exp_thm]) <= std_only | exp_types, (exp_thm, axiom_map[exp_thm])

Path("runs.tsv").write_text("\n".join(runs) + "\n")
Path("axioms.tsv").write_text("\n".join(rows) + "\n")
print(len(runs) - 1, "runs and", len(reports), "axiom reports; clientEight axioms =", len(c8))
