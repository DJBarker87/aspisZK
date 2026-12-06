import AspisDepositLayer1Statement17
import AspisDepositLayer2Plug16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix17
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

open AspisRefine.Pool.VaultConfig.Sequence13 AspisRefine.BorrowFix16Plug

/-- The round-11 consumer, through the corrected round-16 plug, with
physical write admission derived from the adopted occurrence frame. -/
theorem deposit_layer2_plug17
    (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports) (root : Execution21)
    (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat)
    (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n)
    (frame : TokenFrame17 root)
    (system : solana_pubkey.Pubkey) (t : ObservedTransaction13) (rss : List (List Receipt1))
    (systemDifferent : system ≠ token)
    (preprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system t.1)
    (committed : t.1.committed = true)
    (rootEnumeration : t.1.instructions = t.2.map Prod.fst)
    (soleRoot : t.2.map Prod.fst = [root])
    (threading : Thread21 t.1.instructions t.1.entry t.1.tentative)
    (receiptAssembly : rss = t.2.map (fun r => scopedReceipts16 token [] r.1))
    (onlyPool : PoolCalls11 pool root = 1) :
    PhysicalTransaction pool token (a 6).key t rss ∧
    SolvencyConclusion4 pool token (a 6).key [rss] t.1.before t.1.after := by
  have admission := write_physical_admission17 h frame
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  exact deposit_layer2_plug16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n
    fixed dataEq different unique laneOwner pageOwner samePage nonnative carried
    entryData entryLamports entryOwner clones metadata sites tokenId reached height topSdk
    accepted topOne allSuccess handler admission system t rss systemDifferent preprocess committed
    rootEnumeration soleRoot threading receiptAssembly onlyPool

#print axioms deposit_layer2_plug17
end AspisRefine.BorrowFix17
end
