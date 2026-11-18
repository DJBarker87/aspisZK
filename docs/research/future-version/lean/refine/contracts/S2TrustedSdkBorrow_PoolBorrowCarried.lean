import AspisX2.Funs

/-! Corrected encoding of the ADOPTED S2TrustedSdkBorrow read-side row.
Pool trust map: try_borrow_data and Ref::deref. SDK solana-account-info 2.3.0
lib.rs:121-125: data.try_borrow(), mapped to AccountBorrowFailed on failure.
The returned shared reference reads the AccountInfo's OWN carried cell.
No physical state parameter; no success assertion; no entry reconstruction.
A cell interpretation is a snapshot, never an implicit clock. -/
namespace AspisX2
open Aeneas Aeneas.Std

abbrev PoolCellBytes := alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8

def _root_.AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
    (cellBytes : PoolCellBytes) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = cellBytes a.data

#print axioms AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried
end AspisX2
