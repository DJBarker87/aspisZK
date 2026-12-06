import AspisPoolSuccess
import AspisPoolDispatchPlan
import AspisPoolLayoutChecks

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
    ∃ inputs layout marker plan feePlan created runtime1 runtime2 host1 verified master markerImage,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,plan,feePlan,created),runtime1) ∧
      pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
        .ok (.Ok verified,host1) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok markerImage ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage created =
        .ok (.Ok ()) := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at h
  obtain ⟨loaded,hl,h⟩ := bind_ok_inv _ _ _ h
  cases loaded with
  | Err e => simp at h
  | Ok inputs =>
    obtain ⟨⟨prepared,rt1⟩,hp,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases prepared with
    | Err e => simp at h
    | Ok prepared =>
      rcases prepared with ⟨layout,marker,plan,feePlan,created⟩
      dsimp only at h
      simp only [core.convert.FromSame, bind_ok] at h
      accepted_steps h
      all_goals
        first
        | (solve | simp_all only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq,
            core.convert.FromSame,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual])
        | (exfalso; have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) =
              Result.ok _›; simp only [bind_ok, Result.ok.injEq] at hb; subst hb;
            have he := Result.ok_injective h; simp only [Prod.mk.injEq, reduceCtorEq, false_and] at he)
        | (have he := Result.ok_injective h; cases he
           refine ⟨inputs,layout,marker,plan,_,created,rt1,_,_,_,_,_,hl,hp,
             by assumption,by assumption,by assumption,by assumption,by assumption⟩)

/-- The emitted terminal has one optional fee stage, after withdrawal settlement
and before the final writes. The `none` branch has no fee call and the runtime
after withdrawal settlement is the final runtime; the `some` branch calls the
emitted fee settlement once, from that runtime. -/
theorem terminal_fee_stage {R H : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts
      data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker withdrawal feePlan created runtime1 runtime2 host1 verified master markerImage,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,withdrawal,feePlan,created),runtime1) ∧
      pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
        .ok (.Ok verified,host1) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start withdrawal =
        .ok (.Ok (),runtime2) ∧
      (match feePlan with
       | none => runtime2 = runtimeOut
       | some p => pair_forest.settle_terminal_fee_v1 inst runtime2 accounts master
           layout.token_start inputs.withdrawal p = .ok (.Ok (),runtimeOut)) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok markerImage ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage created =
        .ok (.Ok ()) := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at h
  obtain ⟨loaded,hl,h⟩ := bind_ok_inv _ _ _ h
  cases loaded with
  | Err e => simp at h
  | Ok inputs =>
    obtain ⟨⟨prepared,rt1⟩,hp,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases prepared with
    | Err e => simp at h
    | Ok prepared =>
      rcases prepared with ⟨layout,marker,plan,feePlan,created⟩
      dsimp only at h
      simp only [core.convert.FromSame, bind_ok] at h
      accepted_steps h
      all_goals
        first
        | (have hp' := Result.ok_injective h
           have he := core.result.Result.Ok.inj (congrArg Prod.fst hp')
           have hr := congrArg (fun x => x.2.1) hp'
           dsimp only at hr
           cases he
           cases hr
           refine ⟨inputs,layout,marker,plan,_,created,rt1,_,_,_,_,_,hl,hp,
             by assumption,by assumption,by assumption,?_,by assumption,by assumption⟩
           first
           | rfl
           | (cases ‹core.result.Result Unit solana_program_error.ProgramError × R› with
              | mk xr xrt =>
                cases xr with
                | Err e =>
                  dsimp only at *
                  simp only [Result.ok.injEq, reduceCtorEq] at *
                | Ok u =>
                  have ha := core.ops.control_flow.ControlFlow.Continue.inj
                    (Result.ok_injective ‹Result.ok (core.ops.control_flow.ControlFlow.Continue u) = _›)
                  assumption))
        | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
            core.convert.FromSame,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
           obtain ⟨h1,-⟩ := h; subst h1
           have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
           simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

/-- Preparation preserves the planner's request, master and plan into the
returned layout, before marker creation. -/
theorem prepare_terminal_plan {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,feePlan,created),runtimeOut)) :
    ∃ master is_native,
      Slice.index_usize accounts 0#usize = .ok master ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints is_native rent = .ok (.Ok plan) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
       cases he
       exact ⟨_,_,by assumption,by assumption,by assumption⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1,-⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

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
#print axioms terminal_fee_stage
#print axioms prepare_terminal_plan
#print axioms terminal_write_boundaries
#print axioms terminal_process_call
end AspisRefine.Pool
