"""Retain the authority of both legs, including the adjusted fee plan."""
from pathlib import Path
import sys

p = Path(__file__).resolve().parent
v = p.parent
history = (v / "funds11/OrderedHistory.lean").read_text()
vault = (p / "proofs/Vault7.lean").read_text()
head = vault[:vault.index('macro "vaultLane"')]
head = head.replace("import AspisV2Pool.Funs", "import Payout7")
head = head.replace("namespace V2.Pin7", "namespace V2.Pin7.Legs")
head = head.replace("stepVaultTry", "stepLegTry").replace("1200000", "3000000")
head += """
open V2.Pin7.Writes V2.Pin7.Custody
def Authority (p key : PK) (hints : vault.VaultBumpHintsV1) (b : U8) :
    Option CustodyPlan24 → Prop
  | some (.Spl plan) => hints.vault_authority = b ∧ plan.authority_bump = b ∧
      vault.stored_vault_authority p key b = .ok (.Ok plan.authority)
  | _ => True

theorem authorities (eq : PoolPubkeyEqRow) {p : PK}
"""
s = history[history.index("theorem plan_custody_transfers_w24_payout_eq"):history.index("/-- Scale agreement between a tracked")]
head += s[s.index("    {accounts"):s.index("    match req.payment")] + """    Authority p master_acct.key hints master.vault_authority_bump wd ∧
    Authority p master_acct.key hints master.vault_authority_bump fee := by
"""
body = s[s.index("  unfold plan_custody_transfers_w24"):]
body = body.replace("stepTry ", "stepLegTry ")
body = body.replace("have hWdAmt := plan_legacy_withdrawal_amount_only", "have hWdAuth := plan_authority eq")
body = body.replace("have hWdAmt := hNatAmt (hval ▸ hr)", "")
body = body.replace("exact ⟨rfl, fun _ => plan_legacy_withdrawal_amount_only (hval ▸ hr1)⟩", "exact ⟨trivial,plan_authority eq (hval ▸ hr1)⟩")
body = body.replace("""exact ⟨fun _ => hWdAmt, fun _ => by
          simpa [paid, planUnitScale] using plan_legacy_withdrawal_amount_only (hval1 ▸ hr3)⟩""", "exact ⟨hWdAuth,plan_authority eq (plan := val1) (hval1 ▸ hr3)⟩")
for line in body.splitlines():
    if "exact ⟨rfl, fun" in line or "exact ⟨fun _ => hWdAmt" in line:
        body = body.replace(line.strip(), "exact ⟨trivial,trivial⟩")
i = body.rindex("exact ⟨trivial,trivial⟩")
body = body[:i] + body[i:].replace("exact ⟨trivial,trivial⟩", "exact ⟨hWdAuth,trivial⟩")
out = head + body + (p / "legs.lean.in").read_text()
Path(sys.argv[1]).write_text("\n".join(line.rstrip() for line in out.splitlines()) + "\n")
