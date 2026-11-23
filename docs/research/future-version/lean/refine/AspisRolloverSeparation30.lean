import contracts.EntryAccountSeparation_poolAccountsAt30
import AspisRolloverConsistency30

/-! Round 30. The adopted item-13 occurrence row for the eleven entry infos and
eleven distinct keys supply the data-handle and guard separation used by the
finite observation check. No successful SDK observation is used. -/
set_option autoImplicit false
namespace AspisRefine.BorrowFix30
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix14

theorem data_handles_distinct30
    (accounts : Nat → solana_account_info.AccountInfo) (guards : Fin 11 → Guard14)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30 accounts guards)
    (keys : Function.Injective (fun i : Fin 11 => (accounts i.val).key)) :
    Function.Injective (fun i : Fin 11 => (accounts i.val).data) := by
  intro i j equal
  by_contra different
  exact (separation i j (fun h => different (keys h))).1 equal

theorem ref_guards_distinct30
    (accounts : Nat → solana_account_info.AccountInfo) (guards : Fin 11 → Guard14)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt30 accounts guards)
    (keys : Function.Injective (fun i : Fin 11 => (accounts i.val).key)) :
    Function.Injective guards := by
  intro i j equal
  by_contra different
  exact (separation i j (fun h => different (keys h))).2 equal

#print axioms data_handles_distinct30
#print axioms ref_guards_distinct30
end AspisRefine.BorrowFix30
