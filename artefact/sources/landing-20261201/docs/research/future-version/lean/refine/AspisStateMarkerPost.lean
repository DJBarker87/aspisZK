import AspisStateMarkerAdmission
import AspisPoolMarkerCreationCalls
import AspisPoolTerminalWritePhysical

/-! Status: target not yet established. Source provenance of the final marker
image and the physical effect of its last write. No transaction invariant. -/
namespace AspisRefine.State
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

/-- The image returned by the actual address-authenticating planner is the
successful emitted encoding of its payload. No codec correctness row. -/
theorem planner_encodes_payload
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      .ok (.Ok planned)) :
    aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
      .ok (.Ok planned.encoded_marker) := by
  unfold nullifier.plan_pair_forest_nullifier_marker_consumption_v1 at h
  obtain ⟨res,hencode,h⟩ := bind_ok_inv _ _ _ h
  cases res with
  | Err e =>
    simp [core.result.Result.map_err,
      nullifier.plan_pair_forest_nullifier_marker_consumption_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1NullifierMarkerFormatErrorPoolV1ProgramError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    accepted_steps h
  | Ok image =>
    simp only [core.result.Result.map_err, bind_ok] at h
    accepted_steps h
    all_goals
      have he := core.result.Result.Ok.inj (Result.ok_injective h)
      cases he
      exact hencode

/-- Preparation preserves the exact payload, including the request nullifier,
through the creation helper. This covers transfers and withdrawals. -/
theorem preparation_encodes_nullifier {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,ready,plan,feePlan,created),runtimeOut)) :
    ∃ payload,
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload =
        .ok (.Ok ready.encoded_marker) := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame, bind_ok] at h
  layout_steps h
  all_goals
    first
    | (have hp := Result.ok_injective h
       have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
       have hr := congrArg Prod.snd hp
       cases he
       cases hr
       cases ‹core.result.Result (nullifier.PlannedPairForestNullifierMarkerV1 × Option Usize)
         solana_program_error.ProgramError × R› with
       | mk xr xrt =>
         cases xr with
         | Err e =>
           dsimp only at *
           simp only [Result.ok.injEq, reduceCtorEq] at *
         | Ok a =>
           have ha := core.ops.control_flow.ControlFlow.Continue.inj
             (Result.ok_injective ‹Result.ok (core.ops.control_flow.ControlFlow.Continue a) = _›)
           subst ha
           have unchanged := (marker_creation_result inst _ xrt program _ _ _ _ _ _ a.1 rent a.2
             (by assumption)).1
           have encoded := planner_encodes_payload program _ _ _ (by assumption)
           rw [← unchanged] at encoded
           exact ⟨_,by assumption,encoded⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1,-⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

/-- Every successful public terminal calls its last marker boundary with an
image produced by the emitted encoder from the loaded request's nullifier.
This is source provenance, not yet a decoder/nonzero theorem. -/
theorem terminal_marker_image
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (image : Array U8 208#usize) (account : solana_account_info.AccountInfo),
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload = .ok (.Ok image) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) := by
  obtain ⟨hostOut,hhost⟩ := terminal_process_call _ program accounts data slot rent runtime runtimeOut h
  obtain ⟨inputs,layout,ready,plan,feePlan,created,rt1,rt2,host1,verified,master,image,
    hload,hprepare,hverify,hmaster,hsettle,himage,hwrite⟩ := terminal_handler_calls _ _
      program accounts data slot rent runtime runtimeOut () hostOut hhost
  obtain ⟨payload,hnull,hencode⟩ := preparation_encodes_nullifier _ program accounts inputs rent
    runtime rt1 layout ready plan feePlan created hprepare
  have hi : ready.encoded_marker = image := Result.ok_injective himage
  rw [hi] at hencode
  obtain ⟨la,pa,ma,pw,le,hla,hma,wl,wp,wm⟩ :=
    terminal_write_boundaries accounts layout inputs.lane verified image created hwrite
  exact ⟨inputs,layout,payload,image,ma,hload,hnull,hencode,hma,wm⟩

/-- Physical last-boundary effect on a full marker-sized account. The state
is the immediate predecessor of this boundary, not the transaction entry.
No ownership, creation, codec, or persistence property is assumed here. -/
theorem marker_last_write
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState) (account : solana_account_info.AccountInfo)
    (image : Array U8 208#usize)
    (size : (before account.key).copied_data.deref.val.length = 208)
    (h : account_write.write_account_data_v1 account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) = .ok (.Ok ())) :
    let after := post account 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) before
    (after account.key).copied_owner = (before account.key).copied_owner ∧
    (after account.key).copied_lamports = (before account.key).copied_lamports ∧
    (after account.key).copied_data.deref.val = image.val ∧
    ∀ key, key ≠ account.key → after key = before key := by
  have h := boundary account 0#usize
    aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
    (Array.to_slice image) before (by decide) (by simp [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES]) (by simpa [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES] using size.ge) h
  refine ⟨h.1,h.2.1,?_,h.2.2.2⟩
  simpa [aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES, List.drop_eq_nil_iff.mpr size.le] using h.2.2.1

/-- Source-to-last-boundary composition. The endpoint is explicitly local:
the occurrence linker to the realised transaction remains open. -/
theorem terminal_marker_last_write
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
      (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
      (image : Array U8 208#usize) (account : solana_account_info.AccountInfo),
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier
        inputs.request.public = .ok payload.nullifier ∧
      aspis_statement.pool_v1.nullifier_marker.encode_pool_v1_nullifier_marker payload = .ok (.Ok image) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      account_write.write_account_data_v1 account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) ∧
      ∀ before : PhysicalAccountState,
        (before account.key).copied_data.deref.val.length = 208 →
        let after := post account 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice image) before
        (after account.key).copied_owner = (before account.key).copied_owner ∧
        (after account.key).copied_lamports = (before account.key).copied_lamports ∧
        (after account.key).copied_data.deref.val = image.val ∧
        ∀ key, key ≠ account.key → after key = before key := by
  obtain ⟨inputs,layout,payload,image,account,hload,hnull,hencode,haccount,hwrite⟩ :=
    terminal_marker_image program accounts data slot rent runtime runtimeOut h
  exact ⟨inputs,layout,payload,image,account,hload,hnull,hencode,haccount,hwrite,
    fun before size => marker_last_write post boundary before account image size hwrite⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @planner_encodes_payload
#check @preparation_encodes_nullifier
#check @terminal_marker_image
#check @marker_last_write
#check @terminal_marker_last_write
#print axioms planner_encodes_payload
#print axioms preparation_encodes_nullifier
#print axioms terminal_marker_image
#print axioms marker_last_write
#print axioms terminal_marker_last_write
end AspisRefine.State
