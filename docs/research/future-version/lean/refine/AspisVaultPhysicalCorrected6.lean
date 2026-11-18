import AspisVaultPhysicalStatement4

/-! Corrected round-6 Layer 2 statement. No RuntimeAtomic6 application.
Owner item 8 adopts the layered form; item 9 supplies error propagation. -/
noncomputable section
namespace AspisRefine.BorrowFix6Corrected
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4
attribute [local instance] Classical.propDecidable

def AllCallsSucceeded : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => AllCallsSucceeded a ∧ AllCallsSucceeded b
  | .call _ _ _ _ _ success body => success = true ∧ AllCallsSucceeded body

/-- Rollback relation projected on selected account DATA, permitting fee/nonce effects. -/
def PhysicalTransaction (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  PhysicalTransaction4 pool token key t rss ∧
  (t.1.committed = false →
    (t.1.rolledBack key).copied_data = (t.1.before key).copied_data) ∧
  (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded e)

def Layer2Statement : Prop :=
  ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState),
    initial.copied_data.deref.val.length = 165 →
    before key = initial → Transactions13 ts before after →
    List.Forall₂ (PhysicalTransaction pool token key) ts observations →
    SolvencyConclusion4 pool token key observations before after

#print PhysicalTransaction
#print Layer2Statement
#print axioms Layer2Statement
end AspisRefine.BorrowFix6Corrected
end
