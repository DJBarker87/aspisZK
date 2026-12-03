import AspisWithdrawLayout24
import AspisDepositVault16
import AspisWithdrawSourceSteps24

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Payment AspisRefine.Pool
open AspisRefine.BorrowFix1 AspisRefine.BorrowFix3 AspisRefine.BorrowFix4
open AspisRefine.BorrowFix6Corrected AspisRefine.BorrowFix10 AspisRefine.BorrowFix16
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix13 AspisRefine.BorrowFix14
open AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix20
open AspisRefine.BorrowFix21 AspisRefine.BorrowFix22
open AspisRefine.Pool.VaultCons AspisRefine.Pool.VaultCons.Hybrid16
attribute [local instance] Classical.propDecidable
local notation "solana" => processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1

theorem prepare_layout24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtimeOut)) :
    ∃ is_native,
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee is_native inputs.hints =
        .ok (.Ok layout) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  unfold pair_forest.prepare_terminal_marker_v1 at success
  simp only [at0,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals repeat' (source_option10 success <;> accepted_steps24 success)
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    have layoutEq := congrArg Prod.fst same
    dsimp only at layoutEq
    rw [←layoutEq]
    exact ⟨_,by assumption,by assumption⟩

theorem classify_owned24 (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (preparation : nullifier.NullifierMarkerPreparationV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : info.owner = pool)
    (success : nullifier.classify_nullifier_marker_account_v1 pool info = .ok (.Ok preparation)) :
    preparation = .PopulateProgramOwnedZeroed := by
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at row
  unfold nullifier.classify_nullifier_marker_account_v1 at success
  simp only [owner,row,decide_true,bind_ok] at success
  accepted_steps24 success
  all_goals exact (core.result.Result.Ok.inj (Result.ok_injective success)).symm

theorem marker_plan_owned24 (pool : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (value : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : info.owner = pool)
    (success : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 pool info value = .ok (.Ok marker)) :
    marker.preparation = .PopulateProgramOwnedZeroed := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at success
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same]
    apply classify_owned24 pool info _ row owner
    assumption

theorem marker_no_allocate24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (seeds : Slice (Slice U8))
    (planned ready : nullifier.PlannedPairForestNullifierMarkerV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (preparation : planned.preparation = .PopulateProgramOwnedZeroed)
    (success : processor.create_pair_forest_nullifier_marker_if_needed_v1 solana runtime pool (a 0) seeds
      (a 4) (a 5) (a 6) planned rent = .ok (.Ok (ready,created),runtimeOut)) :
    ready = planned ∧ created = none := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at success
  simp [nullifier.PlannedPairForestNullifierMarkerV1.impl.preparation,preparation,
    nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
    nullifier.NullifierMarkerPreparationV1.read_discriminant,lift,bind_ok,
    Bool.false_eq_true,ite_false,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    exact ⟨(congrArg Prod.fst same).symm,(congrArg Prod.snd same).symm⟩

theorem loaded_withdrawal24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (flag : inputs.withdrawal = true)
    (success : pair_forest.load_terminal_inputs_v1 pool (Entry18 a) data = .ok (.Ok inputs)) :
    ∃ pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1,
      inputs.request.public = .Withdrawal pub := by
  unfold pair_forest.load_terminal_inputs_v1 at success
  accepted_steps24 success
  all_goals
    have same := core.result.Result.Ok.inj (Result.ok_injective success)
    rw [←same] at flag ⊢
    first | exact ⟨_,rfl⟩ | cases flag

theorem prepare_selected24 (pool : solana_pubkey.Pubkey)
    (a : Fin 18 → solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (header : history.RootPageHeaderV1) (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (withdrawal feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (rent : solana_rent.Rent) (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (row : AspisContracts.SdkTypeModels.poolPubkeyEq) (owner : (a 4).owner = pool)
    (noFee : inputs.has_fee = false)
    (notNative : vault.is_native_sol_identity_v1 inputs.master.identity = .ok false)
    (selected : pair_forest.plan_pair_forest_spend_layout_v1 pool (Entry18 a) inputs.lane inputs.withdrawal inputs.has_fee false inputs.hints =
      .ok (.Ok (Layout18 header)))
    (success : pair_forest.prepare_terminal_marker_v1 solana pool (Entry18 a) inputs rent runtime =
      .ok (.Ok (Layout18 header,marker,withdrawal,feePlan,created),runtimeOut)) :
    marker.preparation = .PopulateProgramOwnedZeroed ∧ created = none ∧ feePlan = none ∧
    ∃ masterBytes : Array U8 32#usize,
      solana_pubkey.Pubkey.to_bytes (a 0).key = .ok masterBytes ∧
      pair_forest.plan_terminal_withdrawal_v1 pool (Entry18 a) (a 0) inputs.master inputs.request
        11#usize inputs.hints false rent = .ok (.Ok withdrawal) := by
  have at0 : Slice.index_usize (Entry18 a) 0#usize = .ok (a 0) := by simp [Entry18,Slice.index_usize]
  have at4 : Slice.index_usize (Entry18 a) 4#usize = .ok (a 4) := by simp [Entry18,Slice.index_usize]
  have at5 : Slice.index_usize (Entry18 a) 5#usize = .ok (a 5) := by simp [Entry18,Slice.index_usize]
  have at6 : Slice.index_usize (Entry18 a) 6#usize = .ok (a 6) := by simp [Entry18,Slice.index_usize]
  rw [noFee] at selected
  unfold pair_forest.prepare_terminal_marker_v1 pair_forest.plan_terminal_fee_after_withdrawal_v1 at success
  simp only [at0,notNative,selected,Layout18,at4,at5,at6,noFee,Bool.false_eq_true,ite_false,bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame,core.convert.FromSame.from] at success
  accepted_steps24 success
  all_goals repeat' (source_option10 success <;> accepted_steps24 success)
  all_goals
    try casesm* Unit
    have prep := marker_plan_owned24 pool (a 4) _ _ row owner (by assumption)
    have noAlloc := marker_no_allocate24 pool a _ _ _ _ rent runtime runtimeOut prep (by assumption)
    have same := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective success))
    have markerEq := congrArg (fun x => x.2.1) same
    have planEq := congrArg (fun x => x.2.2.1) same
    have createdEq := congrArg (fun x => x.2.2.2.2) same
    have feeEq := congrArg (fun x => x.2.2.2.1) same
    dsimp only at markerEq planEq createdEq feeEq
    refine ⟨?_,?_,?_,_,by assumption,?_⟩
    · rw [←markerEq,noAlloc.1]; exact prep
    · rw [←createdEq]; exact noAlloc.2
    · exact feeEq.symm
    · rw [←planEq]; assumption

#print axioms prepare_layout24
#print axioms classify_owned24
#print axioms marker_plan_owned24
#print axioms marker_no_allocate24
#print axioms loaded_withdrawal24
#print axioms prepare_selected24
end AspisRefine.BorrowFix24
end
