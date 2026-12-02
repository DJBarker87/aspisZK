import AspisFeeL2Plug30
import AspisAllKinds41


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.FeeL1
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22 AspisRefine.BorrowFix24 AspisRefine.Fee27 AspisRefine.Fee28
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisRefine.BorrowFix41 AspisRefine.Pool.VaultConfig.Sequence13

/-- Seven one-instruction kinds: the six of `Tx41` and the withdrawal with a fee. A constructor
carries exactly the hypotheses of that kind's final Layer 1 and Layer 2 plug. -/
inductive TxFee31 (pool token : solana_pubkey.Pubkey) (t : ObservedTransaction13)
    (rss : List (List Receipt1)) : Type where
  | base (x : Tx41 pool token t rss) : TxFee31 pool token t rss
  | withdrawalFee
      (a : Fin 19 → solana_account_info.AccountInfo)
      (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
      (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
      (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
      (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
      (system : solana_pubkey.Pubkey)
      (rowE : AspisContracts.CoreOptionResultCombinators.poolThenSomeUsize24)
      (antecedent : FeeAntecedent19 pool token a data slot rent runtime runtimeOut
        cells lamports root entryIx depth top n)
      (facts : TxFacts41 pool token system root t rss) : TxFee31 pool token t rss

def TxFee31.vault {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} : TxFee31 pool token t rss → solana_pubkey.Pubkey
  | .base x => x.vault
  | .withdrawalFee a .. => (a 12).key

theorem layer2_all_kinds_fee31 {pool token : solana_pubkey.Pubkey} {t : ObservedTransaction13}
    {rss : List (List Receipt1)} (x : TxFee31 pool token t rss) :
    PhysicalTransaction pool token x.vault t rss ∧
    SolvencyConclusion4 pool token x.vault [rss] t.1.before t.1.after := by
  cases x with
  | base x => exact layer2_all_kinds41 x
  | withdrawalFee a data slot rent runtime runtimeOut cells lamports root entryIx depth top n system rowE
      antecedent f =>
    obtain ⟨physical, solvency, -⟩ := withdraw_fee_layer2_30 rowE pool token a data
      slot rent runtime runtimeOut cells lamports root entryIx depth top n antecedent system t rss
      f.systemDifferent f.preprocess f.committed f.rootEnumeration f.soleRoot f.threading f.receiptAssembly
      f.onlyPool
    exact ⟨physical, solvency⟩

#print axioms layer2_all_kinds_fee31

end AspisRefine.FeeL1
end
