import AspisCheckpointEntryCells104
import AspisCheckpointTable74

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix104
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment
open AspisRefine.BorrowFix74

/-- Entry cell lengths for the two accounts read by the reuse-path run. -/
theorem checkpoint_entry_lengths104
    (cells : PoolCellBytes) (table : Fin 12 → solana_account_info.AccountInfo)
    (root : Execution21) (mg cg : core.cell.Ref (Slice U8))
    (mr cr : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (mi : Array U8 384#usize) (ci : Array U8 192#usize)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells (checkpointTable74 table) root)
    (mb : solana_account_info.AccountInfo.try_borrow_data (table 0) = .ok (.Ok mg, mr))
    (mc : core.cell.Ref.Insts.CoreOpsDerefDeref.deref mg = .ok (Array.to_slice mi))
    (cb : solana_account_info.AccountInfo.try_borrow_data (table 9) = .ok (.Ok cg, cr))
    (cc : core.cell.Ref.Insts.CoreOpsDerefDeref.deref cg = .ok (Array.to_slice ci)) :
    (root.pre (table 0).key).copied_data.deref.val.length = 384 ∧
    (root.pre (table 9).key).copied_data.deref.val.length = 192 := by
  have m := checkpoint_entry_cell104 cells (checkpointTable74 table) root 0#usize (table 0) mg mr
    (Array.to_slice mi) carried entry (by simp [checkpointTable74, Slice.index_usize]) mb mc
  have c := checkpoint_entry_cell104 cells (checkpointTable74 table) root 9#usize (table 9) cg cr
    (Array.to_slice ci) carried entry (by simp [checkpointTable74, Slice.index_usize]) cb cc
  constructor
  · rw [← m]; simp
  · rw [← c]; simp

#print axioms checkpoint_entry_lengths104
end AspisRefine.BorrowFix104
end
