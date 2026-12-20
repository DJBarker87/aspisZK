import E2EHarvestReportCampaign
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisE2E.PortH.Night.Sha
open Aeneas Aeneas.Std Aeneas.Std.Result AspisX2 AspisRefine AspisRefine.Pool
private theorem returned_pure {α : Type} (x : α) (digest : Parts → Result DigestBytes) :
    outcome digest (pure x) = .ok x := rfl

private theorem from_residual_err_ne_ok {α : Type}
    {e : core.result.Result Never solana_program_error.ProgramError} {x : α}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      α (core.convert.FromSame solana_program_error.ProgramError) e = .ok (.Ok x)) : False := by
  cases e with
  | Ok n => cases n
  | Err err =>
    unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
    obtain ⟨_, _, hEq⟩ := bind_ok_inv _ _ _ h
    cases Result.ok_injective hEq

private theorem from_residual_pair_ne_ok {α R : Type}
    {e : core.result.Result Never solana_program_error.ProgramError}
    {x : α} {r r' : R}
    (h : (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        α (core.convert.FromSame solana_program_error.ProgramError) e
      ok (r1, r)) = Result.ok (core.result.Result.Ok x, r')) : False := by
  obtain ⟨r1, h1, h2⟩ := bind_ok_inv _ _ _ h
  have hEq : r1 = .Ok x := congrArg Prod.fst (Result.ok_injective h2)
  rw [hEq] at h1
  exact from_residual_err_ne_ok h1

theorem digest_layout (digest : Parts → Result DigestBytes)
    {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent)
    (runtime runtime1 : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready_marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (wplan fplan : Option pair_forest.TerminalWithdrawalPlanV1)
    (created_len : Option Usize)
    (h : outcome digest (prepareTerminal inst program_id accounts inputs rent runtime) =
      .ok (.Ok (layout, ready_marker, wplan, fplan, created_len), runtime1)) :
    ∃ (master_account : solana_account_info.AccountInfo) (is_native : Bool),
      Slice.index_usize accounts 0#usize = .ok master_account ∧
      vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native ∧
      pair_forest.plan_pair_forest_spend_layout_v1 program_id accounts inputs.lane
        inputs.withdrawal inputs.has_fee is_native inputs.hints = .ok (.Ok layout) ∧
      pair_forest.plan_terminal_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints is_native rent = .ok (.Ok wplan) ∧
      pair_forest.plan_terminal_fee_after_withdrawal_v1 program_id accounts master_account
        inputs.master inputs.request layout.token_start inputs.hints inputs.withdrawal
        inputs.has_fee is_native wplan rent = .ok (.Ok fplan) := by
  unfold prepareTerminal at h
  simp only [Bind.bind, outcome_bind, outcome_lift, returned_pure] at h
  obtain ⟨master_account, hMaster, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨is_native, hNat, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨r0, hLay, h⟩ := bind_ok_inv _ _ _ h
  cases r0 with
  | Err _ =>
    simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    exact False.elim (from_residual_pair_ne_ok h)
  | Ok lay =>
    simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
    obtain ⟨r1, _, h⟩ := bind_ok_inv _ _ _ h
    cases r1 with
    | Err _ =>
      simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      exact False.elim (from_residual_pair_ne_ok h)
    | Ok _ =>
      simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
      obtain ⟨r2, _, h⟩ := bind_ok_inv _ _ _ h
      cases r2 with
      | Err _ =>
        simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        exact False.elim (from_residual_pair_ne_ok h)
      | Ok _ =>
        simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨_, _, h⟩ := bind_ok_inv _ _ _ h
        obtain ⟨r3, _, h⟩ := bind_ok_inv _ _ _ h
        cases r3 with
        | Err _ =>
          simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          exact False.elim (from_residual_pair_ne_ok h)
        | Ok val1 =>
          simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
          obtain ⟨r4, hWPlan, h⟩ := bind_ok_inv _ _ _ h
          cases r4 with
          | Err _ =>
            simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            exact False.elim (from_residual_pair_ne_ok h)
          | Ok val2 =>
            simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
            obtain ⟨r5, hFPlan, h⟩ := bind_ok_inv _ _ _ h
            cases r5 with
            | Err _ =>
              simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
              exact False.elim (from_residual_pair_ne_ok h)
            | Ok val3 =>
              simp only [outcome_bind, outcome_lift, returned_pure, core.result.Result.Insts.CoreOpsTry.branch, lift, bind_ok] at h
              obtain ⟨⟨r6, rt6⟩, _, h⟩ := bind_ok_inv _ _ _ h
              obtain ⟨cf6, hCf6, h⟩ := bind_ok_inv _ _ _ h
              cases r6 with
              | Err _ =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf6
                have := Result.ok_injective hCf6; subst this
                simp only [outcome_bind, outcome_lift, returned_pure] at h
                exact False.elim (from_residual_pair_ne_ok h)
              | Ok val4 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch] at hCf6
                have := Result.ok_injective hCf6; subst this
                simp only [outcome_bind, outcome_lift, returned_pure] at h
                rcases val4 with ⟨_, _⟩
                have hEq := Result.ok_injective h
                simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at hEq
                rcases hEq with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
                exact ⟨master_account, is_native, hMaster, hNat, hLay, hWPlan, hFPlan⟩


#print axioms digest_layout
end AspisE2E.PortH.Night.Sha
