import AspisDepositToken16
import AspisDepositWriteEnvironment12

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

theorem existing_writes16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (plan : vault.LegacyDepositTransferPlanV1)
    (loaded : pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs))
    (selected : pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
      inputs.lane inputs.append.root_sequence false = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)))
    (planned : ∃ r, pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false r = .ok (.Ok (.Spl plan)))
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (EntrySlice10 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none (.ExistingSamePage header) inputs = .ok (.Ok ()) := by
  obtain ⟨i1,h1,p1,l1,notNative,s1,pl1⟩ := handler_same_page16 pool a data rent runtime runtimeOut success
  have ei : i1 = inputs := core.result.Result.Ok.inj (Result.ok_injective (l1.symm.trans loaded))
  subst i1
  have eh : h1 = header := pair_forest.PairForestDepositPageModeV1.ExistingSamePage.inj
    (congrArg Prod.fst (core.result.Result.Ok.inj (Result.ok_injective (s1.symm.trans selected))))
  subst h1
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at success
  simp only [loaded,lane,page,notNative,selected,pl1,bind_ok,uncurry_apply_pair,
    prepare_existing10,pair_forest.adjust_deposit_transfer_plan_v1] at success
  accepted_steps success
  all_goals
    have he := Result.ok_injective success
    cases he
    simpa only [pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX] using
      (show pair_forest.write_deposit_accounts_v1 (EntrySlice10 a)
        pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX none (.ExistingSamePage header) inputs = .ok (.Ok ()) by assumption)

theorem write_append16 (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (header : history.RootPageHeaderV1)
    (success : pair_forest.write_deposit_accounts_v1 (EntrySlice10 a) 2#usize none
      (.ExistingSamePage header) inputs = .ok (.Ok ())) :
    ∃ append, history.root_page_append_one_v1 header inputs.append.root = .ok append := by
  unfold pair_forest.write_deposit_accounts_v1 pair_forest.deposit_page_write_v1 at success
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  rw [lane] at success
  simp only [bind_ok] at success
  obtain ⟨out,inner,_⟩ := bind_ok_inv _ _ _ success
  obtain ⟨append,appended,_⟩ := bind_ok_inv _ _ _ inner
  exact ⟨append,appended⟩

variable {pool token : solana_pubkey.Pubkey} {a : Fin 8 → solana_account_info.AccountInfo}
  {data : Slice U8} {rent : solana_rent.Rent} {runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1}
  {cells : PoolCellBytes} {lamports : PoolCellLamports} {root : Execution21}
  {entryIx : solana_instruction.Instruction} {depth top : Usize} {n : Nat}

theorem source_sites16 (h : Antecedent16 pool token a data rent runtime runtimeOut cells lamports root entryIx depth top n) :
    ∃ inputs header plan append, SourceSites10 pool a data inputs header plan append := by
  rcases h with ⟨fixed,dataEq,different,unique,laneOwner,pageOwner,samePage,nonnative,carried,
    entryData,entryLamports,entryOwner,clones,metadata,sites,tokenId,reached,height,topSdk,
    accepted,topOne,allSuccess,handler⟩
  obtain ⟨inputs,header,plan,loaded,hnat,selected,planned⟩ := handler_same_page16 pool a data rent runtime runtimeOut handler
  have writes := existing_writes16 pool a data rent runtime runtimeOut inputs header plan loaded selected ⟨rent,planned⟩ handler
  obtain ⟨append,appended⟩ := write_append16 a inputs header writes
  exact ⟨inputs,header,plan,append,loaded,selected,⟨rent,planned⟩,appended⟩

#print axioms existing_writes16
#print axioms write_append16
#print axioms source_sites16
end AspisRefine.BorrowFix16
end
