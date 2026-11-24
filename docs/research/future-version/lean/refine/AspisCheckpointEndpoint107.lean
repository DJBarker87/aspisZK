import AspisCheckpointObservations107
import AspisWithdrawLayer2Plug18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix107
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix74 AspisRefine.BorrowFix106
open AspisRefine.Pool.VaultConfig.Sequence13

private theorem thread_nil107 {b a : PhysicalAccountState} (h : Thread21 [] b a) : b = a := by
  cases h
  rfl

/-- Threading a sole successful root through a committed transaction identifies
its physical post-state with the transaction's after-state. -/
theorem checkpoint_endpoint107 (root : Execution21) (t : ObservedTransaction13)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative) :
    root.pre = t.1.entry ∧ root.post = t.1.after := by
  rw [rootEnumeration.trans soleRoot] at threading
  cases threading with
  | cons _ _ _ _ entry tail =>
    have eq := thread_nil107 tail
    exact ⟨entry, by simpa [Transaction21.after, committed] using eq⟩

#print axioms checkpoint_endpoint107
end AspisRefine.BorrowFix107
end
