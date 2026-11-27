import AspisPoolSuccess
import AspisPoolDispatchPlan

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Successful public settlement has one shared input/request throughout
preparation, verification, withdrawal settlement and the write stage. -/
theorem terminal_handler_calls {R H : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts
      data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan created runtime1 runtime2 host1 verified master markerImage,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,plan,created),runtime1) ∧
      pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
        .ok (.Ok verified,host1) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok markerImage ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage created =
        .ok (.Ok ()) := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,_,_,_,_,_,_,_,_,by assumption,by assumption,by assumption,
      by assumption,by assumption,by assumption,by assumption⟩

/-- Preparation preserves the planner's request, master and plan into the
returned layout, before marker creation. -/
theorem prepare_terminal_plan {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master,
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) := by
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
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
  | Ok planned =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.lift,bind_ok] at h
    obtain ⟨⟨made,runtime1⟩,hmake,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases made with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok ready =>
      rcases ready with ⟨ready,createdLen⟩
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
      cases he
      exact ⟨master,hm,hplan⟩

/-- The final write stage reaches AccountWriteBoundary for lane and marker,
with the root-page write between them. This asserts call order and successful
writes, not a new SDK byte-write axiom. -/
theorem terminal_write_boundaries
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageWrite laneEnd,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      account_write.write_account_data_v1 laneAccount 0#usize laneEnd
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pageAccount pageWrite = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 markerAccount 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  unfold pair_forest.write_terminal_accounts_v1 at h
  simp only [Aeneas.Std.lift,bind_ok] at h
  accepted_steps h
  all_goals
    exact ⟨_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,h⟩

/-- Public terminal entry delegates to the concrete Solana verifier host. -/
theorem terminal_process_call {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent runtime =
      .ok (.Ok (),runtimeOut)) :
    ∃ hostOut, pair_forest.process_pair_forest_terminal_with_host_v1 inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime () = .ok (.Ok (),runtimeOut,hostOut) := by
  unfold pair_forest.process_pair_forest_terminal_v1 at h
  obtain ⟨⟨res,rt,hostOut⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  exact ⟨hostOut,hc⟩

#print axioms terminal_handler_calls
#print axioms prepare_terminal_plan
#print axioms terminal_write_boundaries
#print axioms terminal_process_call
end AspisRefine.Pool
