import AspisDepositDepth16
import AspisDepositJointInterface10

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

/-- Extract the three source stages preceding preparation, on this same call. -/
theorem handler_stages16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (EntrySlice10 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs is_native mode start count plan,
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence is_native = .ok (.Ok (mode,start,count)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs start count is_native rent = .ok (.Ok plan) := by
  have lane : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX = .ok (a 1) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_LANE_ACCOUNT_INDEX]
  have page : Slice.index_usize (EntrySlice10 a) pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX = .ok (a 2) := by
    simp [EntrySlice10,Slice.index_usize,pair_forest.FOREST_DEPOSIT_CURRENT_PAGE_ACCOUNT_INDEX]
  unfold pair_forest.process_pair_forest_deposit_with_runtime_v1 at success
  simp only [lane,page,bind_ok] at success
  accepted_steps success
  all_goals exact ⟨_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption⟩

theorem plan_count16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize) (is_native : Bool)
    (rent : solana_rent.Rent) (plan : pair_forest.DepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs start count is_native rent = .ok (.Ok plan)) :
    count = 8#usize := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  obtain ⟨r,observed,success⟩ := bind_ok_inv _ _ _ success
  have exactCount : r = .Ok () := by
    cases r with
    | Ok value => cases value; rfl
    | Err error =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at success
  rw [exactCount] at observed
  unfold pair_forest.require_exact_account_count at observed
  simp only [Slice.len,EntrySlice10,Slice.from_val,List.length_cons,List.length_nil] at observed
  split at observed
  · accepted_steps observed
  · rename_i noDiff
    apply UScalar.eq_of_val_eq
    simpa using noDiff

theorem select_eight16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (sequence : U64) (is_native : Bool) (mode : pair_forest.PairForestDepositPageModeV1) (start : Usize)
    (success : pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
      lane sequence is_native = .ok (.Ok (mode,start,8#usize))) :
    ∃ header, mode = .ExistingSamePage header ∧ start = 3#usize ∧ is_native = false := by
  unfold pair_forest.select_deposit_page_mode_v1 pair_forest.deposit_expected_accounts_v1 at success
  cases is_native
  · simp only [Bool.false_eq_true, ite_false, bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      first
      | solve
        | have impossible := congrArg (fun x => x.2.2.val) he
          norm_num [pair_forest.FOREST_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
            pair_forest.FOREST_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible
      | have hs := congrArg (fun x => x.2.1) he
        have hm := congrArg Prod.fst he
        exact ⟨_,hm.symm,hs.symm,rfl⟩
  · simp only [ite_true, bind_ok] at success
    accepted_steps success
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective success)
      have impossible := congrArg (fun x => x.2.2.val) he
      norm_num [pair_forest.FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_GENESIS_PAGE_ACCOUNT_COUNT,
        pair_forest.FOREST_NATIVE_DEPOSIT_ROLLOVER_ACCOUNT_COUNT,UScalar.ofNatCore_val_eq] at impossible

theorem plan_spl16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (rent : solana_rent.Rent)
    (plan : pair_forest.DepositTransferPlanV1)
    (success : pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok plan)) :
    ∃ p : vault.LegacyDepositTransferPlanV1, plan = .Spl p := by
  unfold pair_forest.plan_deposit_transfer_v1 at success
  simp only [Bool.false_eq_true, ite_false] at success
  accepted_steps success
  all_goals exact ⟨_,(core.result.Result.Ok.inj (Result.ok_injective success)).symm⟩

/-- Successful preparation is irrelevant to this classification: an eight-
account handler success can only select ExistingSamePage. -/
theorem handler_same_page16
    (pool : solana_pubkey.Pubkey) (a : Fin 8 → solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.process_pair_forest_deposit_with_runtime_v1 solana pool
      (EntrySlice10 a) data rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs header plan,
      pair_forest.load_deposit_inputs_v1 pool (EntrySlice10 a) data = .ok (.Ok inputs) ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok false ∧
      pair_forest.select_deposit_page_mode_v1 pool (EntrySlice10 a) (a 1) (a 2)
        inputs.lane inputs.append.root_sequence false = .ok (.Ok (.ExistingSamePage header,3#usize,8#usize)) ∧
      pair_forest.plan_deposit_transfer_v1 pool (EntrySlice10 a) inputs 3#usize 8#usize false rent = .ok (.Ok (.Spl plan)) := by
  obtain ⟨inputs,is_native,mode,start,count,plan,loaded,hnat,selected,planned⟩ := handler_stages16 pool a data rent runtime runtimeOut success
  have countEq := plan_count16 pool a inputs start count is_native rent plan planned
  subst count
  obtain ⟨header,modeEq,startEq,natEq⟩ := select_eight16 pool a inputs.lane inputs.append.root_sequence is_native mode start selected
  subst mode; subst start; subst natEq
  obtain ⟨p,rfl⟩ := plan_spl16 pool a inputs rent plan planned
  exact ⟨inputs,header,p,loaded,hnat,selected,planned⟩

#print axioms handler_stages16
#print axioms plan_count16
#print axioms select_eight16
#print axioms handler_same_page16
end AspisRefine.BorrowFix16
end
