#!/usr/bin/env python3
"""Generate unified AuditClientTen.lean (importing compose.Compose, ArithDecision,
ClientTenBound15, RealWalletCoupling10, and RealWithdrawalWitness10 in one Lean
environment) and verify every source, run receipt, and axiom report."""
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
IsoBatch8a IsoBatch8b MonoIso8 ClientEightBound15 Rollback8 Obligations8""".split()

proof9_modules = """ByteRunEquiv9 PrivateDraws9 WireMatch9 OpenHashRefine9
DiscrepancyBridge9 RealWalletCoupling9""".split()

proof10_modules = """StdLib10 Transition10 ClientTenBound15
RealWalletCoupling10 RealWithdrawalWitness10 Satisfier10 SatisfierSpend10""".split()

compose_audit_theorems = [
    "V2.Compose.privacyLimitWithSeed_bounds",
    "V2.Compose.Experiment.privacy_of_sim",
    "V2.Compose.Experiment.privacy",
    "V2.Compose.compose_of_serial_sim",
    "V2.Compose.v2_composed_security_of_sim",
    "V2.Compose.v2_composed_security_pin5",
]

upstream_audit_theorems = [
    "V2.Coupling.Fifteen.clientEight",
    "V2.Coupling.Fifteen.Arith.arrayLess_proved",
    "V2.Coupling.Fifteen.Arith.contains_proved",
    "V2.Coupling.Fifteen.Arith.zeroizing_proved",
    "V2.Coupling.Fifteen.Arith.truncate_proved",
    "V2.Coupling.Fifteen.Arith.clear_proved",
    "V2.Coupling.Fifteen.Arith.isErr_proved",
    "V2.Coupling.Fifteen.Arith.sort32_proved",
    "V2.Coupling.Fifteen.Arith.dedup32_proved",
    "V2.Coupling.Fifteen.Arith.reverse32_proved",
    "V2.Coupling.Fifteen.Arith.reverse8_proved",
    "V2.Coupling.Fifteen.Arith.iteratorAny_proved",
    "V2.Coupling.Fifteen.Arith.sliceSortUnstableU16_proved",
    "V2.Coupling.Fifteen.Arith.vecDedup16_proved",
    "V2.Coupling.Fifteen.Arith.decision15_arithmetic_exact",
    "V2.Coupling.R3.FieldOrder.acceptedConflict",
]

ELIMINATED_STDLIB_AXIOMS = {
    "core.result.Result.is_err",
    "core.iter.traits.iterator.Iterator.any.default",
    "zeroize.Zeroizing",
    "Array.Insts.CoreCmpPartialOrdArray.lt",
    "core.num.U8.reverse_bits",
    "core.num.U32.reverse_bits",
    "core.ops.range.Range.contains",
    "core.slice.Slice.sort_unstable",
    "alloc.vec.Vec.truncate",
    "alloc.vec.Vec.clear",
    "alloc.vec.Vec.dedup",
    "Array.Insts.ZeroizeZeroize.zeroize",
    "zeroize.Zeroize.Blanket.zeroize",
    "zeroize.Zeroizing.new",
    "zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize",
    "zeroize.Zeroizing.Insts.CoreConvertAsRef.as_ref",
    "zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref",
}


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


root = Path("proof10")
src = root / "src"

proof9_names = collect_theorems(Path("proof9") / "src", proof9_modules)
proof10_names = collect_theorems(src, proof10_modules)
all_names = compose_audit_theorems + upstream_audit_theorems + proof9_names + proof10_names
assert all_names and len(set(all_names)) == len(all_names), all_names

audit_imports = [
    "compose.Compose",
    "compose.NonVacuity",
    "compose.AuditProbe",
    "ClientEightBound15",
    "ArithDecision",
    "ArithSeparation",
] + proof9_modules + proof10_modules

audit_text = (
    "".join(f"import {m}\n" for m in audit_imports)
    + "\nset_option pp.fullNames true\n"
    + "".join(f"#print axioms {name}\n" for name in all_names)
)
audit_file = src / "AuditClientTen.lean"

if sys.argv[1:] == ["--generate"]:
    audit_file.write_text(audit_text)
    print(" ".join(proof10_modules + ["AuditClientTen"]))
    sys.exit()

if sys.argv[1:] == ["--proof8-targets"]:
    print(" ".join(proof8_modules))
    sys.exit()

if sys.argv[1:] == ["--proof9-targets"]:
    print(" ".join(proof9_modules))
    sys.exit()

if sys.argv[1:] == ["--proof6-base"]:
    print(" ".join(proof6_base))
    sys.exit()

assert audit_file.read_text() == audit_text
assert len(sys.argv) == 2 and re.fullmatch("[a-f0-9]{40}", sys.argv[1])
rev = sys.argv[1]

ext_targets = [
    "ext10/AspisV2/TypesExternal", "ext10/AspisV2/Types", "ext10/AspisV2/FunsExternal", "ext10/AspisV2/Funs",
    "ext10/AspisV2Prover/TypesExternal", "ext10/AspisV2Prover/Types", "ext10/AspisV2Prover/FunsExternal", "ext10/AspisV2Prover/Funs",
]
compose_targets = [
    "main_cone10/compose/Live",
    "main_cone10/compose/Experiment",
    "main_cone10/compose/Security",
    "main_cone10/compose/Compose",
    "main_cone10/compose/NonVacuity",
    "main_cone10/compose/AuditProbe",
]
arith_key_targets = [
    "arith10/ArithStdLib",
    "arith10/ArithTerminal",
    "arith10/ArithMaskBridge",
    "arith10/ArithCommit",
    "arith10/ArithOpening",
    "arith10/ArithReplay",
    "arith10/ArithDecision",
    "arith10/ArithSeparation",
    "arith10/OrderedCampaign15",
    "arith10/OrderedBound15",
]
all_targets = (
    ext_targets
    + compose_targets
    + arith_key_targets
    + deps5
    + ["proof6/" + m for m in proof6_base]
    + ["proof8/" + m for m in proof8_modules]
    + ["proof9/" + m for m in proof9_modules]
    + ["proof10/" + m for m in proof10_modules + ["AuditClientTen"]]
)

runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
for target in all_targets:
    pkg, m = target.split("/", 1)
    base = Path(pkg)
    log = (base / "logs" / (m + ".log")).read_text()
    if pkg in ("main_cone10", "arith10"):
        assert not re.search(r"error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:", log), (pkg, m)
    else:
        assert not re.search(r"warning:|error:|sorryAx|ofReduceBool|trustCompiler|panic|backtrace:", log), (pkg, m)
    receipt = (base / "logs" / (m + ".time")).read_text().strip()
    name, code, seconds, rss, swap, sha = receipt.split("\t")
    expected_name = m.replace("/", ".") if pkg in ("main_cone10", "arith10") else m
    assert name == expected_name and code == swap == "0" and float(seconds) > 0 and int(rss) > 0, (pkg, m, receipt)
    assert sha == hashlib.sha256((base / "src" / (m + ".lean")).read_bytes()).hexdigest(), (pkg, m)
    runs.append(f"{pkg}/{m}\t{code}\t{seconds}\t{rss}\t{swap}\t{sha}\t{rev}")

pat = r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
reports = re.findall(pat, (root / "logs" / "AuditClientTen.log").read_text())
assert [n for n, _ in reports] == all_names, (len(all_names), len(reports))

rows = ["theorem\taxioms"]
axiom_map: dict[str, list[str]] = {}
for name, group in reports:
    axs = sorted(x.strip() for x in group.split(",") if x.strip())
    axiom_map[name] = axs
    rows.append(name + "\t" + ", ".join(axs))

std_only = {"Classical.choice", "Quot.sound", "propext"}
exp_types = {"solana_pubkey.Pubkey", "alloc.rc.Rc", "core.cell.Ref", "core.cell.RefCell"}

# 1. Verify zero external axioms on all 13 value-only stdlib proofs, Transition10, RealWithdrawalWitness10, ByteRun9
for pure_thm in (
    "V2.Compose.privacyLimitWithSeed_bounds",
    "V2.Coupling.R3.FieldOrder.acceptedConflict",
    "V2.ClientProof.ByteRun9.uniformOfFintype_zk_eq_zk3",
    "V2.ClientProof.ByteRun9.words_succ_split",
    "V2.ClientProof.ByteRun9.save_eq_lookup_cons",
    "V2.ClientProof.ByteRun9.byteRun_eq_deferred_gen",
    "V2.ClientProof.ByteRun9.byteRun_eq_deferred",
    "V2.Coupling.Fifteen.Arith.arrayLess_proved",
    "V2.Coupling.Fifteen.Arith.contains_proved",
    "V2.Coupling.Fifteen.Arith.zeroizing_proved",
    "V2.Coupling.Fifteen.Arith.truncate_proved",
    "V2.Coupling.Fifteen.Arith.clear_proved",
    "V2.Coupling.Fifteen.Arith.isErr_proved",
    "V2.Coupling.Fifteen.Arith.sort32_proved",
    "V2.Coupling.Fifteen.Arith.dedup32_proved",
    "V2.Coupling.Fifteen.Arith.reverse32_proved",
    "V2.Coupling.Fifteen.Arith.reverse8_proved",
    "V2.Coupling.Fifteen.Arith.iteratorAny_proved",
    "V2.Coupling.Fifteen.Arith.sliceSortUnstableU16_proved",
    "V2.Coupling.Fifteen.Arith.vecDedup16_proved",
    "V2.ClientProof.transitionOK_builder_pub",
    "V2.ClientProof.transitionOK_published",
    "V2.ClientProof.RealWitness10.realFields_eq",
    "V2.ClientProof.RealWitness10.realValid",
    "V2.ClientProof.RealWitness10.realCorrectTree",
    "V2.ClientProof.RealWitness10.realWithdrawal_honestInput10",
    "V2.ClientProof.Satisfier10.drive_payAll",
    "V2.ClientProof.Satisfier10.drive_askAll",
    "V2.ClientProof.Satisfier10.oracleRun_const",
    "V2.ClientProof.Satisfier10.covers_const",
    "V2.ClientProof.Satisfier10.qpriv_le_rMax",
    "V2.ClientProof.Satisfier10.tag_injective",
    "V2.ClientProof.SatisfierSpend10.drive_askSeqV",
    "V2.ClientProof.SatisfierSpend10.oracleRun_key",
    "V2.ClientProof.SatisfierSpend10.covers_key",
    "V2.ClientProof.SatisfierSpend10.accAfter_last",
    "V2.ClientProof.SatisfierSpend10.lookup_head",
    "V2.ClientProof.SatisfierSpend10.accAfter_pos",
    "V2.ClientProof.SatisfierSpend10.nf_not_injective",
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

# 3. Verify NONE of the 17 eliminated value-only stdlib axioms appear anywhere in clientTen or v2_composed_security_real_wallet
c8 = set(axiom_map["V2.Coupling.Fifteen.clientEight"])
c10 = set(axiom_map["V2.Coupling.Fifteen.clientTen"])
c_pin5 = set(axiom_map["V2.Compose.v2_composed_security_pin5"])
c_real = set(axiom_map["V2.ClientProof.RealWallet10.v2_composed_security_real_wallet"])

for label, axset in [("clientTen", c10), ("v2_composed_security_real_wallet", c_real)]:
    leaked = axset & ELIMINATED_STDLIB_AXIOMS
    assert not leaked, f"Eliminated value-only stdlib axioms leaked into {label}: {leaked}"

# 4. Zero hash-oracle axioms in ordered_aligned_real_wallet, ordered_discrepancy_eq_zero, decision15_arithmetic_exact
hash_axioms = {"aspis_prover.host_hashv", "speed_kernels.sha256_fast.sha256"}
for thm in (
    "V2.Coupling.Fifteen.Arith.decision15_arithmetic_exact",
    "V2.Coupling.Fifteen.ordered_aligned_real_wallet",
    "V2.Coupling.Fifteen.ordered_discrepancy_eq_zero",
):
    bad = set(axiom_map[thm]) & hash_axioms
    assert not bad, f"Hash axioms in {thm}: {bad}"

# 5. Zero new axioms beyond union(v2_composed_security_pin5, clientEight)
extra_c10 = c10 - c8
assert not extra_c10, f"Unexpected new axioms in clientTen vs clientEight: {extra_c10}"
extra_real = c_real - (c_pin5 | c8)
assert not extra_real, f"Unexpected new axioms in v2_composed_security_real_wallet: {extra_real}"

# 6. Joint satisfier: same 101 base facts as the real-wallet theorem, nothing added or lost
sat = set(axiom_map["V2.ClientProof.Satisfier10.satisfier_security"])
assert sat == c_real, (sat ^ c_real)

# 7. Spend satisfier and serial real-wallet theorem: the same 101 facts, nothing added or lost
for spend_thm in (
    "V2.ClientProof.SatisfierSpend10.v2_composed_security_real_wallet_serial",
    "V2.ClientProof.SatisfierSpend10.spend_security",
    "V2.ClientProof.SatisfierSpend10.spend_security_strong",
):
    assert set(axiom_map[spend_thm]) == c_real, (spend_thm, set(axiom_map[spend_thm]) ^ c_real)

Path("runs.tsv").write_text("\n".join(runs) + "\n")
Path("axioms.tsv").write_text("\n".join(rows) + "\n")
print(
    f"{len(runs) - 1} runs and {len(reports)} axiom reports; "
    f"clientEight={len(c8)}, clientTen={len(c10)}, "
    f"composed_pin5={len(c_pin5)}, composed_real_wallet={len(c_real)}"
)
