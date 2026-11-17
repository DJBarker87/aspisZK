import AspisPoolSuccess
import AspisPoolPhysicalFrame
import AspisPoolSettlementPath
import contracts.SdkTypeModels_poolPubkeyEq
import contracts.S2TrustedSdkBorrow_poolTryBorrowDataBytes

/-! Status: target not yet established. Local emitted-source admission result;
not the requested committed-transaction invariant. -/
namespace AspisRefine.State
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- A populated marker image is nonzero. The decoder equation is retained
separately: nonzero invalid data is also unspendable. -/
def Occupied (program : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) : Prop :=
  (state key).copied_owner = program ∧
  history.page_bytes_are_zero (state key).copied_data.deref = .ok false

/-- No successful classification can admit a Pool-owned, nonzero image.
This uses the emitted classifier, including all malformed-image branches. -/
theorem classifier_excludes_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (state account.key).copied_owner)
    (preparation : nullifier.NullifierMarkerPreparationV1)
    (accepted : nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok preparation)) :
    ¬ Occupied program state account.key := by
  rintro ⟨owned,nonzero⟩
  have owner : account.owner = program := ownerRead.trans owned
  unfold nullifier.classify_nullifier_marker_account_v1 at accepted
  rw [eqRow account.owner program] at accepted
  simp only [owner, decide_true] at accepted
  accepted_steps accepted
  all_goals
    first
    | (exfalso; solve | simp_all only [Result.ok.injEq, Bool.true_eq_false])
    | (have bytes := borrowRow account _ _ _ (by assumption) (by assumption)
       dsimp only at bytes
       simp_all only [Result.ok.injEq,Bool.false_eq_true])

/-- The address-authenticating emitted planner reaches the same classifier. -/
theorem plan_has_classifier
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      .ok (.Ok planned)) :
    ∃ preparation, nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok preparation) := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  accepted_steps h
  all_goals exact ⟨_,by assumption⟩

/-- Every successful preparation, for transfers and withdrawals alike,
classified the marker before the creation CPI. No poststate claim is made. -/
theorem prepare_has_classifier {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ account preparation,
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      nullifier.classify_nullifier_marker_account_v1 program account = .ok (.Ok preparation) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  obtain ⟨master,hm,h⟩ := bind_ok_inv _ _ _ h
  pool_try
  pool_take
  pool_take
  pool_try
  pool_take
  pool_take
  pool_take
  pool_take
  pool_try
  obtain ⟨res,hplan,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [Aeneas.Std.lift,bind_ok] at h
    obtain ⟨⟨made,runtime1⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok ready =>
      rcases ready with ⟨ready,createdLen⟩
      simp only [bind_ok] at h
      have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
      cases he
      obtain ⟨prep,hclass⟩ := plan_has_classifier program _ _ _ (by assumption)
      exact ⟨_,prep,by assumption,hclass⟩

/-- Concrete emitted terminal entry: some marker account in its actual
account slice was not Pool-owned with a nonzero image on entry. This is only
the admission half of STATE, with entry owner reconstruction explicit. -/
theorem terminal_admission
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (ownerRead : ∀ i account, Slice.index_usize accounts i = .ok account →
      account.owner = (state account.key).copied_owner)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs layout marker plan created rt1 account,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program accounts inputs rent runtime = .ok (.Ok (layout,marker,plan,created),rt1) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      ¬ Occupied program state account.key := by
  obtain ⟨hostOut,hhost⟩ := terminal_process_call _ program accounts data slot rent runtime runtimeOut h
  obtain ⟨inputs,layout,marker,plan,created,rt1,rt2,host1,verified,master,image,
    hload,hprepare,rest⟩ := terminal_handler_calls _ _ program accounts data slot rent runtime runtimeOut
      () hostOut hhost
  obtain ⟨account,preparation,ha,hc⟩ := prepare_has_classifier _ program accounts inputs rent
    runtime rt1 layout marker plan created hprepare
  exact ⟨inputs,layout,marker,plan,created,rt1,account,hload,hprepare,ha,classifier_excludes_occupied eqRow state borrowRow
    program account (ownerRead _ _ ha) preparation hc⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#print Occupied
#check @classifier_excludes_occupied
#check @plan_has_classifier
#check @prepare_has_classifier
#check @terminal_admission
#print axioms classifier_excludes_occupied
#print axioms plan_has_classifier
#print axioms prepare_has_classifier
#print axioms terminal_admission
end AspisRefine.State
