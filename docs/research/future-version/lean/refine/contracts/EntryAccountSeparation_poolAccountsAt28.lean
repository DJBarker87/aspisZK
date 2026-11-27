import AspisX2.Funs

/-! Owner decision 19 November item 13: distinct addresses handed to one
program invocation have separate data and borrow state. This is the occurrence
form for the ten entry infos of one genesis deposit invocation (the eight-entry
form is poolAccountsAt23). The supplied guard family designates that
invocation's per-account guards, before observations are assumed. It asserts
nothing about repeated entries with the same address. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.EntryAccountSeparation.poolAccountsAt28
    (accounts : Nat → solana_account_info.AccountInfo)
    (guards : Fin 10 → core.cell.Ref (Slice U8)) : Prop :=
  ∀ i j : Fin 10, (accounts i.val).key ≠ (accounts j.val).key →
    (accounts i.val).data ≠ (accounts j.val).data ∧ guards i ≠ guards j

end AspisX2
