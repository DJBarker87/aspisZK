import AspisPoolLayoutChecks
import AspisPoolMarkerCreationCalls
import AspisPoolWriteSourceChecks

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

theorem prepare_layout_call {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane
      inputs.withdrawal inputs.hints = .ok (.Ok layout) := by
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
      assumption

/-- Retain the page index and page planner equation as well as every write
check. These are needed to derive disjointness from the source layout. -/
theorem terminal_write_locations
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageIndex pageWrite pageError laneEnd laneLen pageLen markerLen,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts pageIndex = .ok pageAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      pair_forest.terminal_page_write_v1 layout.page laneAccount.key lane.tree.root
        verified.authenticated.value.verified_afterstate = .ok (pageIndex,pageWrite,pageError) ∧
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok laneEnd ∧
      pair_forest.account_data_len_v1 laneAccount = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 pageAccount = .ok (.Ok pageLen) ∧
      pair_forest.created_or_account_data_len_v1 created markerAccount = .ok (.Ok markerLen) ∧
      pair_forest.write_range_fits_v1 laneLen 0#usize laneEnd
        (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 pageWrite pageLen = .ok true ∧
      pair_forest.write_range_fits_v1 markerLen 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Slice.len (Array.to_slice image)) = .ok true ∧
      account_write.write_account_data_v1 laneAccount 0#usize laneEnd
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pageAccount pageWrite = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 markerAccount 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  unfold pair_forest.write_terminal_accounts_v1 at h
  obtain ⟨la,hla,h⟩ := bind_ok_inv _ _ _ h
  simp only [pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value,bind_ok] at h
  obtain ⟨⟨pi,pw,pe⟩,hpage,h⟩ := bind_ok_inv _ _ _ h
  dsimp only [Aeneas.Std.uncurry] at h
  obtain ⟨pa,hpa,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨ma,hma,h⟩ := bind_ok_inv _ _ _ h
  simp only [Aeneas.Std.lift,bind_ok] at h
  accepted_steps h
  all_goals
    exact ⟨la,pa,ma,pi,pw,pe,_,_,_,_,hla,hpa,hma,hpage,by assumption,
      by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,
      by assumption,by assumption,h⟩

#print axioms prepare_layout_call
#print axioms terminal_write_locations
end AspisRefine.Pool
