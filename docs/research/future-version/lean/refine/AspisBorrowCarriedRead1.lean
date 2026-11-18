import contracts.EntryData

namespace AspisRefine.BorrowFix1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment

/-- Physical read only for this passed account at this entry occurrence. -/
theorem physical_borrow (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entry : AspisContracts.EntryData cellBytes accounts root)
    (i : Usize) (a : solana_account_info.AccountInfo) (guard release bytes)
    (member : Slice.index_usize accounts i = .ok a)
    (borrow : solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    bytes = (root.pre a.key).copied_data.deref :=
  (carried a guard release bytes borrow read).trans (entry i a member)

/-- Clone reads require explicit carried-cell provenance to an entry account.
This does not assert that the opaque clone preserves cells. -/
theorem physical_clone_borrow (cellBytes : PoolCellBytes)
    (accounts : Slice solana_account_info.AccountInfo) (root : Execution21)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (entry : AspisContracts.EntryData cellBytes accounts root)
    (i : Usize) (a clone : solana_account_info.AccountInfo) (guard release bytes)
    (member : Slice.index_usize accounts i = .ok a)
    (sharing : clone.data = a.data)
    (borrow : solana_account_info.AccountInfo.try_borrow_data clone = .ok (.Ok guard, release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    bytes = (root.pre a.key).copied_data.deref := by
  have h := carried clone guard release bytes borrow read
  rw [sharing] at h
  exact h.trans (entry i a member)

#print axioms physical_borrow
#print axioms physical_clone_borrow
end AspisRefine.BorrowFix1
