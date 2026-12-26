#!/usr/bin/env python3
"""Generate unified AuditClientNine.lean (importing both compose.Compose and ClientEightBound15
in one Lean environment) and verify every source, run receipt, and axiom report."""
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

proof8_modules = """BitReversalCore8 SecretPair7 BitReversal8 HonestPremises8 IsoBase8 IsoEngine8
IsoBatch8a IsoBatch8b MonoIso8 ClientEightBound15 Rollback8 RealWithdrawalWitness8 Obligations8""".split()

proof9_modules = """ByteRunEquiv9 PrivateDraws9 WireMatch9 OpenHashRefine9
DiscrepancyBridge9 RealWalletCoupling9""".split()

compose_audit_theorems = [
    "V2.Compose.privacyLimitWithSeed_bounds",
    "V2.Compose.Experiment.privacy_of_sim",
    "V2.Compose.Experiment.privacy",
    "V2.Compose.compose_of_serial_sim",
    "V2.Compose.v2_composed_security_of_sim",
    "V2.Compose.v2_composed_security_pin5",
]

client8_audit_theorems = [
    "V2.Coupling.Fifteen.clientEight",
    "V2.ClientProof.Obligations8.rank12_iff_columns_passes",
    "V2.ClientProof.Obligations8.hiding_rank_f5_matches_joint",
    "V2.ClientProof.Obligations8.trace_guard_w24_matches_rank12",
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


root = Path("proof9")
src = root / "src"

proof9_names = collect_theorems(src, proof9_modules)
all_names = compose_audit_theorems + client8_audit_theorems + proof9_names
assert all_names and len(set(all_names)) == len(all_names), all_names

audit_imports = [
    "compose.Compose",
    "compose.NonVacuity",
    "compose.AuditProbe",
    "ClientEightBound15",
    "Obligations8",
    "RealWithdrawalWitness8",
] + proof9_modules

audit_text = (
    "".join(f"import {m}\n" for m in audit_imports)
    + "\nset_option pp.fullNames true\n"
    + "".join(f"#print axioms {name}\n" for name in all_names)
)
audit_file = src / "AuditClientNine.lean"

if sys.argv[1:] == ["--generate"]:
    audit_file.write_text(audit_text)
    print(" ".join(proof9_modules + ["AuditClientNine"]))
    sys.exit()

if sys.argv[1:] == ["--proof8-targets"]:
    print(" ".join(proof8_modules))
    sys.exit()

if sys.argv[1:] == ["--proof6-base"]:
    print(" ".join(proof6_base))
    sys.exit()

assert audit_file.read_text() == audit_text
assert len(sys.argv) == 2 and re.fullmatch("[a-f0-9]{40}", sys.argv[1])
rev = sys.argv[1]

ext_targets = [
    "ext8/AspisV2/TypesExternal", "ext8/AspisV2/Types", "ext8/AspisV2/FunsExternal", "ext8/AspisV2/Funs",
    "ext8/AspisV2Prover/TypesExternal", "ext8/AspisV2Prover/Types", "ext8/AspisV2Prover/FunsExternal", "ext8/AspisV2Prover/Funs",
]
compose_targets = [
    "main_cone9/compose/Live",
    "main_cone9/compose/Experiment",
    "main_cone9/compose/Security",
    "main_cone9/compose/Compose",
    "main_cone9/compose/NonVacuity",
    "main_cone9/compose/AuditProbe",
]
all_targets = (
    ext_targets
    + compose_targets
    + deps5
    + ["proof6/" + m for m in proof6_base]
    + ["proof8/" + m for m in proof8_modules]
    + ["proof9/" + m for m in proof9_modules + ["AuditClientNine"]]
)

runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for target in all_targets:
    pkg, m = target.split("/", 1)
    base = Path(pkg)
    log = (base / "logs" / (m + ".log")).read_text()
    if not target.startswith("main_cone9/"):
        assert not re.search(r"warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:", log), (pkg, m)
    else:
        assert not re.search(r"error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:", log), (pkg, m)
    receipt = (base / "logs" / (m + ".time")).read_text().strip()
    name, code, seconds, rss, swap, sha = receipt.split("\t")
    expected_name = m.replace("/", ".") if pkg == "main_cone9" else m
    assert name == expected_name and code == swap == "0" and float(seconds) > 0 and int(rss) > 0, (pkg, m, receipt)
    assert sha == hashlib.sha256((base / "src" / (m + ".lean")).read_bytes()).hexdigest(), (pkg, m)
    runs.append(f"{pkg}/{m}\t{code}\t{seconds}\t{rss}\t{swap}\t{sha}\t{rev}")

pat = r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
reports = re.findall(pat, (root / "logs" / "AuditClientNine.log").read_text())
assert [n for n, _ in reports] == all_names, (len(all_names), len(reports))

rows = ["theorem\taxioms"]
axiom_map: dict[str, list[str]] = {}
for name, group in reports:
    axs = sorted(x.strip() for x in group.split(",") if x.strip())
    axiom_map[name] = axs
    rows.append(name + "\t" + ", ".join(axs))

std_only = {"Classical.choice", "Quot.sound", "propext"}
exp_types = {"solana_pubkey.Pubkey", "alloc.rc.Rc", "core.cell.Ref", "core.cell.RefCell"}

# 1. Verify zero external axioms on pure theorems
for pure_thm in (
    "V2.Compose.privacyLimitWithSeed_bounds",
    "V2.ClientProof.ByteRun9.uniformOfFintype_zk_eq_zk3",
    "V2.ClientProof.ByteRun9.words_succ_split",
    "V2.ClientProof.ByteRun9.save_eq_lookup_cons",
    "V2.ClientProof.ByteRun9.byteRun_eq_deferred_gen",
    "V2.ClientProof.ByteRun9.byteRun_eq_deferred",
    "V2.ClientProof.PrivateDraws9.bytes_block_eq_octets",
    "V2.ClientProof.PrivateDraws9.value_zeroBlk",
    "V2.ClientProof.PrivateDraws9.block_ne_zeroBlk",
    "V2.ClientProof.PrivateDraws9.nonzero_of_ok",
    "V2.ClientProof.PrivateDraws9.rustRunningSeq_of_ok",
    "V2.ClientProof.PrivateDraws9.helper_draws_of_ok",
    "V2.ClientProof.WireMatch9.siblings_congr",
    "V2.ClientProof.WireMatch9.wire_encode_release_eq",
    "V2.ClientProof.WireMatch9.openingBytes_eq_wire_opening",
    "V2.ClientProof.WireMatch9.pad_eq_wire_pad",
    "V2.ClientProof.WireMatch9.hints_eq_wire_hintsAt",
    "V2.ClientProof.WireMatch9.attemptWireOk_eq_wire_encode",
    "V2.ClientProof.OpenHashRefine9.openHash_oraclePair_proved",
    "V2.ClientProof.DiscrepancyBridge9.gate_rank_guards_match",
):
    assert set(axiom_map[pure_thm]) <= std_only, (pure_thm, axiom_map[pure_thm])

# 2. Experiment-level theorems use only std + the 4 Solana runtime types carried by Experiment
for exp_thm in (
    "V2.Compose.Experiment.privacy_of_sim",
    "V2.Compose.Experiment.privacy",
    "V2.ClientProof.ByteRun9.experiment_law_eq_adaptive_oracle",
    "V2.ClientProof.ByteRun9.experiment_law_eq_adaptive_oracle_aux",
    "V2.ClientProof.ByteRun9.live_simCampaign_eq_fourteen_simulation",
):
    assert set(axiom_map[exp_thm]) <= std_only | exp_types, (exp_thm, axiom_map[exp_thm])

# 3. clientEight preserves exact 36-axiom footprint, and prover-typed bridge theorems introduce zero new axioms
c8 = axiom_map["V2.Coupling.Fifteen.clientEight"]
assert len(c8) == 36, (len(c8), c8)
for prover_thm in (
    "V2.ClientProof.WireMatch9.fields_of_trial_ok",
    "V2.ClientProof.WireMatch9.discrepancy_eq_zero_of_aligned",
    "V2.ClientProof.OpenHashRefine9.openHash_attempt_eq_trial",
    "V2.ClientProof.OpenHashRefine9.concrete_sha256_eq_trial",
    "V2.ClientProof.DiscrepancyBridge9.arithmetic_of_gate_and_wire",
):
    assert set(axiom_map[prover_thm]) <= set(c8), (prover_thm, set(axiom_map[prover_thm]) - set(c8))

# 4. v2_composed_security_real_wallet introduces zero new axioms beyond union(v2_composed_security_pin5, clientEight)
c_pin5 = set(axiom_map["V2.Compose.v2_composed_security_pin5"])
c_real = set(axiom_map["V2.ClientProof.RealWallet9.v2_composed_security_real_wallet"])
extra_ax = c_real - (c_pin5 | set(c8))
assert not extra_ax, f"Unexpected new axioms in v2_composed_security_real_wallet: {extra_ax}"

Path("runs.tsv").write_text("\n".join(runs) + "\n")
Path("axioms.tsv").write_text("\n".join(rows) + "\n")
print(
    f"{len(runs) - 1} runs and {len(reports)} axiom reports; "
    f"clientEight={len(c8)}, composed_pin5={len(c_pin5)}, composed_real_wallet={len(c_real)}"
)
