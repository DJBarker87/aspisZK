#!/usr/bin/env python3
"""Headline axiom audit of the UNIFY10 environment.

usage: audit_unify10.py --generate    write AuditUnify10.lean in the current directory
       audit_unify10.py REV           check logs of audit10/AuditUnify10 and write
                                      axioms-unify10.tsv and runs-unify10.tsv

Each declaration is printed with `#print axioms` in ONE Lean process that imports the
headline modules of the whole stack (Pool-side funds theorems, composed security, the
real-wallet cone, the linked spend, the arithmetic discrepancy)."""
from __future__ import annotations

import hashlib
import re
import sys
from pathlib import Path

IMPORTS = [
    "funds11.ComposedSoundness",
    "funds12.ComposedSoundness",
    "compose.Compose",
    "RealWalletCoupling9",
    "SatisfierSpend10",
    "SpendLinked10",
    "PoolExpiry6",
    "SettlementExpiry6",
]
HEADLINES = [
    "V2.Funds11.v2_theoremA5_pin5",
    "V2.Funds11.v2_theoremB6_pin5",
    "V2.Funds12.v2_theoremA5_pin5",
    "V2.Funds12.v2_theoremA5_pin5_call",
    "V2.Funds12.v2_theoremB6_pin5",
    "V2.Funds12.v2_theoremB6_pin5_level",
    "V2.Compose.v2_composed_security_pin5",
    "V2.ClientProof.RealWallet10.v2_composed_security_real_wallet",
    "V2.ClientProof.RealWallet10.real_wallet_privacy10",
    "V2.ClientProof.SatisfierSpend10.v2_composed_security_real_wallet_serial",
    "V2.ClientProof.SatisfierSpend10.spend_security",
    "V2.ClientProof.SpendLinked10.link_record",
    "V2.ClientProof.SpendLinked10.spend_security_linked",
    "V2.ClientProof.RealWallet9.v2_composed_security_real_wallet",
    "V2.ClientProof.RealWallet9.real_wallet_privacy_with_discrepancy",
    # AUDITFIX: the restated assumptions and the satisfiable interface
    "V2.Funds11.Poseidon2OptionB3Game.bound",
    "V2.Funds11.seqPoseidon2Break24_mass_le_game",
    "V2.Funds11.chronoFailure_mass_le",
    "V2.Compose.Experiment.collision_le",
    "V2.Compose.Experiment.redirect_serial_le",
    "V2.Compose.v2_composed_security_of_sim",
    "V2.Compose.v2_composed_security_of_sim_opening",
    "V2.Compose.v2_composed_security_pin5_opening",
    "V2.ClientProof.RealWallet10.v2_composed_security_real_wallet_opening",
    "V2.ClientProof.Satisfier10.satisfier_security",
    # REDO6: payment expiry
    "V2.Expiry6.terminal_accepted_not_expired",
    "V2.Expiry6.terminal_expired_error",
    "V2.Expiry6.process_instruction_asq2_not_expired",
    "V2.Expiry6.processAtW24_spend_not_expired",
].copy()
FRESH_IMPORTS = ["ArithBound", "FreshComplete"]
FRESH_HEADLINES = ["V2.Coupling.Fifteen.Arith.discrepancy_eq_zero",
                   "V2.Complete.fresh_driver_noPublication_bound"]
FORBIDDEN = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")


def text_of(imports: list[str], names: list[str]) -> str:
    return ("".join(f"import {m}\n" for m in imports) + "\nset_option pp.fullNames true\n"
            + "".join(f"#print axioms {n}\n" for n in names))


# The discrepancy and fresh-driver bounds live in the coupling14 lane (join10 `V2.Compose.Call` copy in Accepted14),
# which declares a structure named like `compose.Adapter`'s: it is audited in its own process.
AUDITS = [("AuditUnify10", IMPORTS, HEADLINES),
          ("AuditFresh10", FRESH_IMPORTS, FRESH_HEADLINES)]

if sys.argv[1:] == ["--generate"]:
    for mod, imps, names in AUDITS:
        Path(f"{mod}.lean").write_text(text_of(imps, names))
    sys.exit()

assert len(sys.argv) == 2 and re.fullmatch("[a-f0-9]{40}", sys.argv[1]), sys.argv
rev = sys.argv[1]
base = Path("audit10")
pat = r"'([^'\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
rows = ["theorem\taxioms"]
runs = ["target\texit\twall_s\tpeak_rss_kib\tswaps\tsource_sha256\tsource_revision"]
count = 0
for mod, imps, names in AUDITS:
    audit_text = text_of(imps, names)
    assert (base / f"src/{mod}.lean").read_text() == audit_text
    log = (base / f"logs/{mod}.log").read_text()
    assert not re.search(r"error:|sorryAx|ofReduceBool|trustCompiler", log)
    reports = re.findall(pat, log)
    assert [n for n, _ in reports] == names, [n for n, _ in reports]
    for name, group in reports:
        axs = sorted(x.strip() for x in group.split(",") if x.strip())
        assert not set(axs) & set(FORBIDDEN), name
        rows.append(f"{name}\t{', '.join(axs)}")
        count += 1
    _, code, secs, rss, swap, sha = (base / f"logs/{mod}.time").read_text().strip().split("\t")
    assert code == swap == "0"
    assert sha == hashlib.sha256((base / f"src/{mod}.lean").read_bytes()).hexdigest()
    runs.append(f"audit10/{mod}\t{code}\t{secs}\t{rss}\t{swap}\t{sha}\t{rev}")
Path("axioms-unify10.tsv").write_text("\n".join(rows) + "\n")
Path("runs-unify10.tsv").write_text("\n".join(runs) + "\n")
print("audit ok:", count, "declarations")
