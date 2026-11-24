import AspisCheckpointSelectedLane94
import AspisCheckpointTable74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix119
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash59
open aspis_statement.pool_v1.pair_forest_accounts

/-- The selected state, not only its root, is the corresponding round-86 lane. -/
theorem checkpoint_selected_state119
    (master : Array U8 32#usize) (b : Fin 8 → U8) (t : Fin 8 → Tree12)
    (lanes : Array LaneState59 8#usize)
    (decoded : lanes.val = [⟨b 0,master,0#u8,t 0⟩,⟨b 1,master,1#u8,t 1⟩,
      ⟨b 2,master,2#u8,t 2⟩,⟨b 3,master,3#u8,t 3⟩,
      ⟨b 4,master,4#u8,t 4⟩,⟨b 5,master,5#u8,t 5⟩,
      ⟨b 6,master,6#u8,t 6⟩,⟨b 7,master,7#u8,t 7⟩])
    (i : Fin 8) :
    (lanes.val[i.val]'(by simp)) =
      ⟨b i, master, UScalar.ofNat i.val (by scalar_tac), t i⟩ := by
  fin_cases i <;> simp [decoded]

/-- The selected lane is distinct from both checkpoint write accounts. -/
theorem checkpoint_selected_keys119
    (table : Fin 12 → solana_account_info.AccountInfo)
    (unique : Function.Injective (fun i => (table i).key)) (i : Fin 8) :
    (table ⟨i.val + 1, by omega⟩).key ≠ (table 9).key ∧
    (table ⟨i.val + 1, by omega⟩).key ≠ (table 0).key := by
  fin_cases i <;> constructor <;> intro h <;> have hidx := unique h <;> simp at hidx

#print axioms checkpoint_selected_state119
#print axioms checkpoint_selected_keys119
end AspisRefine.BorrowFix119
end
