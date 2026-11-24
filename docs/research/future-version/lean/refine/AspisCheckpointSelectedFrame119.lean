import AspisCheckpointSelectedState119
import AspisCheckpointLaneState118

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix119
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.Pool.VaultConfig.Sequence13

/-- The endpoint's non-written-account frame applies at every selected lane. -/
theorem checkpoint_selected_frame119
    (table : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (table i).key))
    (checkpoint : ObservedTransaction13)
    (frame : ∀ key, key ≠ (table 9).key → key ≠ (table 0).key →
      (checkpoint.1.after key).copied_data = (checkpoint.1.entry key).copied_data)
    (i : Fin 8) :
    (checkpoint.1.after (table ⟨i.val + 1, by omega⟩).key).copied_data =
      (checkpoint.1.entry (table ⟨i.val + 1, by omega⟩).key).copied_data := by
  obtain ⟨h9, h0⟩ := checkpoint_selected_keys119 table unique i
  exact frame _ h9 h0

#print axioms checkpoint_selected_frame119
end AspisRefine.BorrowFix119
end
