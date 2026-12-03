import AspisPoolSettlementPath

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

/-- Marker preparation reaches the actual creation helper after computing
the withdrawal plan. The created-length witness is the same one returned by
that helper, not a fresh account-data observation. -/
theorem prepare_terminal_creation {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,feePlan,created),runtimeOut)) :
    ∃ master is_native markerAccount payer system seeds planned,
      Slice.index_usize accounts 0#usize = .ok master ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      Slice.index_usize accounts layout.payer_index = .ok payer ∧
      Slice.index_usize accounts layout.system_program_index = .ok system ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints is_native rent = .ok (.Ok plan) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
        markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut) := by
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
           cases ha
           exact ⟨_,_,_,_,_,_,_,by assumption,by assumption,by assumption,by assumption,
             by assumption,by assumption,by assumption⟩)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1,-⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

/-- Exact result split for the marker helper. Existing markers perform no
runtime call and return no created length; created markers return the length
of the same copied account that passed the source recheck and rent check. -/
theorem marker_creation_result {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey)
    (master markerAccount payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
      markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut)) :
    marker = planned ∧
    ((created = none ∧ runtimeOut = runtime) ∨
      ∃ (seed : Str) (copy : account_write.AccountCopyV1),
        processor.create_or_allocate_with_seed_copy_with_rent_v1 inst runtime payer markerAccount
          master seed system aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          program seeds rent = .ok (.Ok copy,runtimeOut) ∧
        created = some (alloc.vec.Vec.len copy.copied_data) ∧
        ∃ preparation,
          nullifier.recheck_pair_forest_nullifier_marker_copy_v1 program markerAccount copy =
            .ok (.Ok preparation) ∧
          core.cmp.PartialEq.ne.trait_default
            nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1
            preparation .PopulateProgramOwnedZeroed = .ok false) := by
  unfold processor.create_pair_forest_nullifier_marker_if_needed_v1 at h
  obtain ⟨preparation,hprep,h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨b,hb,h⟩ := bind_ok_inv _ _ _ h
  cases b with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at h
    pool_try
    pool_reject_true
    pool_take
    pool_reject_false
    have hp := Result.ok_injective h
    have hr := congrArg Prod.snd hp
    have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
    cases he
    cases hr
    exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
  | true =>
    simp only [ite_true] at h
    pool_take
    pool_try
    obtain ⟨⟨res,rt⟩,hcall,h⟩ := bind_ok_inv _ _ _ h
    dsimp only [Aeneas.Std.uncurry] at h
    cases res with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | Ok copy =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      pool_try
      pool_reject_true
      pool_reject_false
      have hp := Result.ok_injective h
      have hr := congrArg Prod.snd hp
      have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
      cases he
      cases hr
      exact ⟨rfl,Or.inr ⟨_,copy,hcall,rfl,_,by assumption,by assumption⟩⟩

/-- The populate result enforces exactly 208 bytes. Mere recheck success is
insufficient: a System-owned empty copy classifies as CreateOrAllocateSystemOwned.
That broader draft is rejected and recorded in Round 10. -/
theorem populate_marker_copy_length
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (copy : account_write.AccountCopyV1)
    (h : nullifier.recheck_pair_forest_nullifier_marker_copy_v1 program account copy =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    alloc.vec.Vec.len copy.copied_data =
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES := by
  unfold nullifier.recheck_pair_forest_nullifier_marker_copy_v1 at h
  split at h
  · obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
    simp at h
  · split at h
    · obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
      simp at h
    · split at h
      · obtain ⟨owned,howned,h⟩ := bind_ok_inv _ _ _ h
        cases owned with
        | true =>
          simp only [ite_true] at h
          split at h
          · obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
            simp at h
          · rename_i hn
            apply UScalar.val_eq_imp
            simpa using hn
        | false =>
          simp only [Bool.false_eq_true,ite_false] at h
          obtain ⟨system,hsystem,h⟩ := bind_ok_inv _ _ _ h
          obtain ⟨isSystem,hisSystem,h⟩ := bind_ok_inv _ _ _ h
          cases isSystem with
          | false =>
            simp only [Bool.false_eq_true,ite_false] at h
            obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
            simp at h
          | true =>
            simp only [ite_true] at h
            obtain ⟨empty,hempty,h⟩ := bind_ok_inv _ _ _ h
            cases empty with
            | true => simp at h
            | false =>
              simp only [Bool.false_eq_true,ite_false] at h
              obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
              simp at h
      · obtain ⟨e,he,h⟩ := bind_ok_inv _ _ _ h
        simp at h

private theorem preparation_of_ne_false (p : nullifier.NullifierMarkerPreparationV1)
    (h : core.cmp.PartialEq.ne.trait_default
      nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1
      p .PopulateProgramOwnedZeroed = .ok false) : p = .PopulateProgramOwnedZeroed := by
  cases p <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1.eq,
    nullifier.NullifierMarkerPreparationV1.read_discriminant] at h ⊢

/-- On the entire successful helper domain, the created-length shortcut is
exactly 208 bytes or absent. Absence also proves no runtime-state change. -/
theorem marker_created_length {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey)
    (master markerAccount payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
      markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut)) :
    marker = planned ∧ ((created = none ∧ runtimeOut = runtime) ∨
      created = some aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES) := by
  obtain ⟨hm,he | ⟨seed,copy,hcall,hcreated,preparation,hcheck,hne⟩⟩ :=
    marker_creation_result inst runtime runtimeOut program master markerAccount payer system
      seeds planned marker rent created h
  · exact ⟨hm,Or.inl he⟩
  · have he := preparation_of_ne_false preparation hne
    subst preparation
    exact ⟨hm,Or.inr (hcreated.trans (congrArg some (populate_marker_copy_length program markerAccount copy hcheck)))⟩

#print axioms populate_marker_copy_length
#print axioms marker_created_length
#print axioms marker_creation_result
#print axioms prepare_terminal_creation
end AspisRefine.Pool
