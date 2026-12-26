"""Retain the authority check when inverting the SPL transfer planner."""
from pathlib import Path
import sys

p = Path(__file__).resolve().parent
oh = (p.parent / "funds11/OrderedHistory.lean").read_text()
base = (p / "proofs/Vault7.lean").read_text()
start = base[:base.index('macro "vaultLane"')]
start = start.replace("import AspisV2Pool.Funs", "import Canonical7").replace("V2.Pin7", "V2.Pin7.Custody")
start = start.replace("stepVaultTry", "stepCustodyTry")
start += """
open V2.Pin7.Writes
private theorem checked {mint v dest auth amount before balance decimals b plan}
    (h : vault.withdrawal_plan_from_checked_values_v1 mint v dest auth amount before
      balance decimals b = .ok (.Ok plan)) :
    plan.authority = auth ∧ plan.authority_bump = b := by
  unfold vault.withdrawal_plan_from_checked_values_v1 at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  stepCustodyTry h _v _hv
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o
  case none =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o
  case none =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    exact False.elim (ok_err_ne_ok h)
  iterate 11 obtain ⟨_, _, h⟩ := bind_ok_inv h
  cases core.result.Result.Ok.inj (Result.ok_injective h)
  exact ⟨rfl,rfl⟩

"""
rows = (p.parent / "funds2/RuntimeRows24.lean").read_text()
start += rows[rows.index("def PoolPubkeyEqRow "):rows.index("\n\n", rows.index("def PoolPubkeyEqRow "))] + "\n\n"
start += rows[rows.index("theorem pubkey_eq_of_eq "):rows.index("theorem pubkey_shared_ne_of_eq ")]
body = oh[oh.index("private theorem plan_legacy_withdrawal_amount_only"):oh.index("  have hSnd := withdrawal_plan_from_checked_values_v1_sound")].rstrip()
body = body.replace("private theorem plan_legacy_withdrawal_amount_only", "theorem plan_authority (eq : PoolPubkeyEqRow)")
body = body.replace("{hints : Option vault.VaultBumpHintsV1}", "{hints : vault.VaultBumpHintsV1} {stored : U8}")
body = body.replace("destination amount hints =", "destination amount (some hints) stored =")
body = body.replace("plan.amount.val = amount.val * splUnitScale plan.decimals", """hints.vault_authority = stored ∧ plan.authority_bump = stored ∧
      vault.stored_vault_authority program_id pool stored = .ok (.Ok plan.authority)""")
body = body.replace("stepTry ", "stepCustodyTry ").replace("⟨r6, _, hPlan⟩", "⟨r6, hAuth, hPlan⟩")
body += """
                                              obtain ⟨hk,hb⟩ := checked hPlan
                                              obtain ⟨hh,hu,hs,heq,_⟩ := withdrawal_authority hAuth
                                              rw [hk,hb,(pubkey_ne_false_iff eq _ _).mp heq]
                                              exact ⟨hh,hu,hs⟩

"""
Path(sys.argv[1]).write_text(start + body + (p / "settle.lean.in").read_text())
