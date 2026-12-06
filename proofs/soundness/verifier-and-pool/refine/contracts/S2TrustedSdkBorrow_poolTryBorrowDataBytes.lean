import AspisX2.Funs

/-! Pool S2TrustedSdkBorrow read side, research 3dbb6b35d88.
`data` interprets the current account data state by address. A successful
shared data borrow and dereference read those bytes. This success-only
contract adds no borrow-success premise, token parsing, or balance condition.
solana-account-info 2.3.0 lib.rs:121-125 uses RefCell::try_borrow; the returned
Ref and Rc clones share the account cell. Apply this to pre-CPI reads, not
to stale cells across a state-changing invocation. -/
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
    (data : solana_pubkey.Pubkey → Slice U8) : Prop :=
  ∀ a guard release bytes,
    solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard,release) →
    core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
    bytes = data a.key

#print axioms AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
end AspisX2
