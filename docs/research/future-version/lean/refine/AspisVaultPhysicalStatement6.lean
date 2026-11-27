import AspisVaultPhysicalStatement4

/-! Corrected physical Layer 2 interface. Owner decisions 3, 8 and 9.
No emitted opaque function is a premise. Old round-4/5 sources are immutable. -/
noncomputable section
namespace AspisRefine.BorrowFix6
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultCons.Sequence17 AspisRefine.Pool.VaultConfig.Sequence13
open AspisRefine.BorrowFix4
attribute [local instance] Classical.propDecidable

/-- RuntimeErrorAborts, committed branch: every called program succeeded.
Includes Token implementation bodies, although Layer 2 summarizes their effect. -/
def AllCallsSucceeded6 : Execution21 → Prop
  | .atom _ _ => True
  | .seq a b => AllCallsSucceeded6 a ∧ AllCallsSucceeded6 b
  | .call _ _ _ _ _ success body => success = true ∧ AllCallsSucceeded6 body

/-- RuntimeAtomic6: "a failed transaction changes no account" (owner item 3).
The complete rolledBack state is equated, not just its amount projection. -/
def PhysicalTransaction6 (pool token key : solana_pubkey.Pubkey)
    (t : ObservedTransaction13) (rss : List (List Receipt1)) : Prop :=
  PhysicalTransaction4 pool token key t rss ∧
  (t.1.committed = false → t.1.rolledBack = t.1.before) ∧
  (t.1.committed = true → ∀ e ∈ t.1.instructions, AllCallsSucceeded6 e)

def Layer2Statement6 : Prop :=
  ∀ (pool token key : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
    (ts : List ObservedTransaction13) (observations : Observations1)
    (before after : PhysicalAccountState),
    initial.copied_data.deref.val.length = 165 →
    before key = initial → Transactions13 ts before after →
    List.Forall₂ (PhysicalTransaction6 pool token key) ts observations →
    SolvencyConclusion4 pool token key observations before after

#print PhysicalTransaction6
#print Layer2Statement6
#print axioms Layer2Statement6
end AspisRefine.BorrowFix6
end
