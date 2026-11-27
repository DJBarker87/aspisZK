import AspisAllKinds41

/-! Round 42. The constructor index of a `Tx41` (0 existingSamePage, 1 genesisProgramOwned,
2 rolloverProgramOwned, 3 genesisSystemCreated, 4 rolloverSystemCreated, 5 withdrawal), so that a
witness statement can say WHICH kind it inhabits. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix41
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
open AspisRefine.Pool.VaultConfig.Sequence13

def Tx41.kind42 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : Tx41 pool token t rss → Nat
  | .existingSamePage .. => 0
  | .genesisProgramOwned .. => 1
  | .rolloverProgramOwned .. => 2
  | .genesisSystemCreated .. => 3
  | .rolloverSystemCreated .. => 4
  | .withdrawal .. => 5

end AspisRefine.BorrowFix41
end
