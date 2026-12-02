import AspisDepositRootSuccess16
import AspisDepositEndpoints16
import AspisDepositFrames16
import AspisDepositFrameCounter16
import AspisDepositNested16
import AspisDepositTokenEffects16
import AspisDepositScope16

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix16
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

/-- Corrected target: the original conclusion with the missing physical
write admission explicit. The round-10 target remains unchanged. -/
def Statement16 : Prop :=
  ∀ (pool token : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (cells : PoolCellBytes) (lamports : PoolCellLamports)
    (root : Execution21) (entryIx : solana_instruction.Instruction) (depth top : Usize) (n : Nat),
  Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n →
  WritePhysicalAdmission16 pool a data root →
  LocalPhysical10 pool token (a 6).key root ∧ depth = 1#usize ∧
  ∃ (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
      (plan : vault.LegacyDepositTransferPlanV1) (append : history.RootPageAppendOneV1),
    SourceSites10 pool a data inputs header plan append ∧
    plan.instruction.program_id = token ∧
    plan.source = (a 4).key ∧ plan.mint = (a 3).key ∧
    plan.vault = (a 6).key ∧ plan.authority = (a 5).key ∧
    (∃ unit : U64, vault.value_unit_from_decimals plan.decimals = .ok (.Ok unit) ∧ plan.amount.val = inputs.amount.val * unit.val) ∧
    TransferChecked10 token (a 4).key (a 3).key (a 6).key (a 5).key
      plan.amount plan.decimals = .ok plan.instruction ∧
    scopedReceipts16 token [] root = [(plan.instruction,[pool])] ∧
    ∃ bump, vault.pool_v1_vault_token_account_address pool (a 0).key = .ok ((a 6).key,bump)

theorem deposit_layer1_16 : Statement16 := by
  intro pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n h admission
  exact ⟨⟨rootSuccess16 h,endpoints16 h,frames16 h admission,nested16 h,tokenEffects16 h,scope16 h⟩,
    depth16 h,shared16 h⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

/-- The original proposition is false whenever its antecedent has a witness. -/
theorem statement10_false16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ¬ DepositLayer1Statement10 := by
  obtain ⟨badRoot,_,badH,badFrame⟩ := frame_counter16 h
  intro layer1
  rcases badH with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  have result := layer1 pool token a data rent runtime runtimeOut cells lamports badRoot entryIx depth top n
    fixed dataEq different unique laneOwner pageOwner samePage nonnative carried entryData entryLamports entryOwner
    clones metadata sites tokenId reached height topSdk accepted topOne allSuccess handler
  exact badFrame result.1.2.2.1

#print axioms deposit_layer1_16
#print axioms statement10_false16
end AspisRefine.BorrowFix16
end
