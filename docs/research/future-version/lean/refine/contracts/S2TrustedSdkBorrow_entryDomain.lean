import AspisX1.Funs

/-! S2-ENTRY, ASPIS-TRUST-ROWS-20261112.md:140-145 (research).
The emitted Rc/RefCell types are opaque and expose no borrow counter.
Use the SDK's operational characterization of absence of a mutable data
borrow: a shared data borrow can be acquired. solana-account-info 2.3.0
lib.rs:121-125 uses RefCell::try_borrow. At deployed entry all cells are
fresh and unborrowed (entrypoint 2.3.0 lib.rs:413-426,470-480).
This is an entry precondition, not the separate O-BORROW invariant inside
Pool handlers, nor a claim that arbitrary account values satisfy it. -/
namespace AspisX1
open Aeneas Aeneas.Std

def _root_.AspisContracts.S2TrustedSdkBorrow.S2Entry.domain
    (a : solana_account_info.AccountInfo) : Prop :=
  ∃ guard release, solana_account_info.AccountInfo.try_borrow_data a =
    .ok (.Ok guard, release)

#print axioms AspisContracts.S2TrustedSdkBorrow.S2Entry.domain
end AspisX1
