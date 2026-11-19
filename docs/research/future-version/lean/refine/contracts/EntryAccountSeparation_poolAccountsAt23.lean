import AspisX2.Funs

/-! Owner decision 19 November item 13: distinct addresses handed to one
program invocation have separate data and borrow state. The supplied guard
family designates that invocation's per-account guards, before observations
are assumed. This predicate is instantiated once, on its eight entry infos;
it asserts nothing about repeated entries with the same address. -/
set_option autoImplicit false
namespace AspisX2
open Aeneas Aeneas.Std

def _root_.AspisContracts.EntryAccountSeparation.poolAccountsAt23
    (accounts : Fin 8 → solana_account_info.AccountInfo)
    (guards : Fin 8 → core.cell.Ref (Slice U8)) : Prop :=
  ∀ i j, (accounts i).key ≠ (accounts j).key →
    (accounts i).data ≠ (accounts j).data ∧ guards i ≠ guards j

end AspisX2
