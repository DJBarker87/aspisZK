"""Port the exact native and token plan equations and both fee branches."""
from pathlib import Path
import sys

v = Path(__file__).resolve().parent.parent
rows = (v / "funds2/RuntimeRows24.lean").read_text()
native = (v / "funds2/VaultCustody24.lean").read_text()
spl = (v / "funds3/SplVaultCustody24.lean").read_text()
history = (v / "funds11/OrderedHistory.lean").read_text()
vault = (v / "pin21/proofs/Vault7.lean").read_text()
custody = (v / "funds10/Custody.lean").read_text()


def block(s, begin, end="\n\n"):
    i = s.index(begin)
    return s[i:s.index(end, i)] + "\n\n"


head = block(vault, "import ", 'macro "vaultLane"')
head = head.replace("import AspisV2Pool.Funs", "import Credit7")
head = head.replace("namespace V2.Pin7", "namespace V2.Pin7.Payout")
head = head.replace("stepVaultTry", "stepPayoutTry").replace("1200000", "3000000")
head += "open V2.Pin7.Writes V2.Pin7.Custody V2.Pin7.Credit\n"
for label in ("abbrev PoolCellBytes24", "abbrev PoolCellLamports24", "def PoolLamportsCarried24",
              "def DataIsEmptyLinkRow24", "theorem result_lift_eq_ok"):
    head += block(rows, label)
head += block(native, "abbrev NATIVE_SOL_UNIT", "/-! ## 2.")
head += block(native, "theorem plan_native_withdrawal_some_sound")
checked = block(spl, "theorem withdrawal_plan_from_checked_values_v1_sound")
checked = checked.replace("bind_eq_ok_inv", "bind_ok_inv").replace("from_residual_same_ne_ok err plan", "from_residual_ne_ok _ err plan")
leg = block(history, "private theorem plan_legacy_withdrawal_amount_only")
leg = leg.replace("private theorem plan_legacy_withdrawal_amount_only", "theorem plan_legacy_withdrawal_amount_only")
leg = leg.replace("{hints : Option vault.VaultBumpHintsV1}", "{hints : Option vault.VaultBumpHintsV1} {stored : U8}")
leg = leg.replace("amount hints =", "amount hints stored =")
leg = leg.replace("stepTry ", "stepPayoutTry ")
leg = leg.replace("splUnitScale plan.decimals := by", """splUnitScale plan.decimals ∧
    plan.vault_after.val + plan.amount.val = plan.vault_before.val ∧
    plan.destination_after.val = plan.destination_before.val + plan.amount.val ∧
    vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok plan.instruction.program_id := by""")
leg = leg.replace("exact hSnd.2.1", """rw [hSnd.2.2.1, hSnd.2.2.2.2.2.1]
                                              exact ⟨hSnd.2.1, hSnd.2.2.2.2.1, hSnd.2.2.2.2.2.2.1,
                                                hSnd.2.2.2.2.2.2.2.2.2.2.2.2⟩""")
leg = leg.replace("plan_legacy_withdrawal_amount_only", "spl_debit")
body = block(custody, "def paid ") + block(history, "def planUnitScale ")
body += block(history, "theorem plan_custody_transfers_w24_payout_eq", "/-- Scale agreement")
body = body.replace("ℕ", "Nat").replace("stepTry ", "stepPayoutTry ")
body = body.replace("{p sys : PK} {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}", "{p : PK} {cb : PoolCellBytes24} {cl : PoolCellLamports24}")
body = body.replace("(sdk : AdoptedV1SdkRows24 p sys cb rb cl)", "(eq : PoolPubkeyEqRow) (lamp : PoolLamportsCarried24 cl) (empty : DataIsEmptyLinkRow24 cb)")
body = body.replace("sdk.pubkeyEq sdk.lamportsCarried sdk.dataIsEmpty", "eq lamp empty")
for arg in ("hval ▸ hr1", "hval1 ▸ hr3"):
    body = body.replace(f"plan_legacy_withdrawal_amount_only ({arg})", f"(spl_debit ({arg})).1")
assert "plan_legacy_withdrawal_amount_only" not in body
tail = """#print axioms plan_native_withdrawal_some_sound
#print axioms withdrawal_plan_from_checked_values_v1_sound
#print axioms spl_debit
#print axioms plan_custody_transfers_w24_payout_eq
end V2.Pin7.Payout
"""
Path(sys.argv[1]).write_text(head + checked + leg + body + tail)
