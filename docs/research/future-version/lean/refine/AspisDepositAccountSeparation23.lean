import contracts.EntryAccountSeparation_poolAccountsAt23
import AspisDepositConsistency14

set_option autoImplicit false
namespace AspisRefine.BorrowFix23
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14

/-- The adopted occurrence row and eight distinct keys supply the old
carried-data no-alias domain. No successful SDK observation is used. -/
theorem dataHandlesDistinct14
    (accounts : Fin 8 → solana_account_info.AccountInfo) (guards : Fin 8 → Guard14)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23 accounts guards)
    (keys : Function.Injective (fun i => (accounts i).key)) :
    Function.Injective (fun i => (accounts i).data) := by
  intro i j equal
  by_contra different
  exact (separation i j (fun h => different (keys h))).1 equal

/-- The same occurrence row supplies guard separation before Obs14 and
its independent finite check; repeated reads retain the same guard. -/
theorem refGuardsDistinct14
    (accounts : Fin 8 → solana_account_info.AccountInfo) (guards : Fin 8 → Guard14)
    (separation : AspisContracts.EntryAccountSeparation.poolAccountsAt23 accounts guards)
    (keys : Function.Injective (fun i => (accounts i).key)) :
    Function.Injective guards := by
  intro i j equal
  by_contra different
  exact (separation i j (fun h => different (keys h))).2 equal

#print axioms dataHandlesDistinct14
#print axioms refGuardsDistinct14
end AspisRefine.BorrowFix23
