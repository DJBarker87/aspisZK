import AspisX1.Funs

/-! S2TrustedSdkBorrow, AccountInfo::try_borrow_data, verifier map at research
3dbb6b35d88. S2-ENTRY restricts this success contract to accounts with no
outstanding mutable data borrow. `entryDomain` denotes that runtime condition;
`cellBytes` and `refBytes` interpret the opaque SDK cells and guards.
solana-account-info 2.3.0 src/lib.rs:121-125 calls data.try_borrow() and maps
failure to AccountBorrowFailed. No claim of success outside entryDomain.
The five held-borrow test classes W1/S1/D1/C1/I1 are outside S2-ENTRY.
-/
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.tryBorrowData
    (entryDomain : solana_account_info.AccountInfo → Prop)
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8) : Prop :=
  ∀ a, entryDomain a → ∃ r release,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok r, release) ∧
    refBytes r = cellBytes a.data
end AspisX1
