import AspisCheckpointWrites78
import contracts.EntryData

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix104
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- The entry image read through an account's own cell is the physical entry
image, for an account at an observed index of this invocation. -/
theorem checkpoint_entry_cell104
    (cells : PoolCellBytes) (accounts : Slice solana_account_info.AccountInfo)
    (root : Execution21) (i : Usize) (account : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cells)
    (entry : AspisContracts.EntryData cells accounts root)
    (index : Slice.index_usize accounts i = .ok account)
    (borrow : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    bytes = (root.pre account.key).copied_data.deref := by
  exact (carried account guard release bytes borrow read).trans (entry i account index)

#print axioms checkpoint_entry_cell104
end AspisRefine.BorrowFix104
end
