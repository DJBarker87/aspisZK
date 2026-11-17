import AspisStatePayerBoundary8
import AspisStateHandlerLogs5

/-! Status: target not yet established. Source signer extraction, not a new
custody assumption. EntryOwner8 and RuntimeAtomic6 are UNADOPTED, unused here.
RUNTIME-CUSTODY21 is adopted in prose; no stronger signer-origin clause is
installed by this file. -/
noncomputable section
namespace AspisRefine.State.Fold9
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

theorem unit_success_branch9 (call : Result (core.result.Result Unit solana_program_error.ProgramError))
    (result : core.result.Result Unit solana_program_error.ProgramError) (u : Unit)
    (returned : call = .ok result)
    (branch : core.result.Result.Insts.CoreOpsTry.branch result = .ok (core.ops.control_flow.ControlFlow.Continue u)) :
    call = .ok (.Ok ()) := by
  cases result with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch] at branch
  | Ok v => cases v; exact returned

/-- The actual payer validator requires the incoming signing privilege. -/
theorem payer_requires_signer9 (payer system : solana_account_info.AccountInfo)
    (accepted : processor.require_payer_and_system_program payer system = .ok (.Ok ())) :
    payer.is_signer = true := by
  unfold processor.require_payer_and_system_program at accepted
  accepted_steps accepted
  all_goals assumption

/-- Refreshed payer-owner checks retain that same signing requirement. -/
theorem refreshed_payer_requires_signer9 (payer system : solana_account_info.AccountInfo)
    (owner : solana_pubkey.Pubkey)
    (accepted : processor.require_payer_owner_and_system_program_v1 payer owner system = .ok (.Ok ())) :
    payer.is_signer = true := by
  unfold processor.require_payer_owner_and_system_program_v1 at accepted
  accepted_steps accepted
  all_goals assumption

/-- Non-signing input accounts cannot pass the actual payer check. The
non-signing equation is a local source fact; this is not PDA reconstruction. -/
theorem nonsigner_cannot_pay9 (payer system : solana_account_info.AccountInfo)
    (nonsigner : payer.is_signer = false) :
    processor.require_payer_and_system_program payer system ≠ .ok (.Ok ()) := by
  intro accepted
  have signer := payer_requires_signer9 payer system accepted
  simp only [nonsigner,Bool.false_eq_true] at signer

/-- A successful terminal preparation exposes the actual indexed payer and
its required signer flag, before any marker creation is performed. -/
theorem terminal_computed_payer_signer9 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime after : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (initial out : List (AspisRefine.Pool.Combined30.Entry R))
    (computed : AspisRefine.Pool.Combined30.prepareTrace inst program accounts inputs rent runtime initial =
      .ok ((.Ok (layout,marker,plan,created),after),out)) :
    ∃ payer system,
      Slice.index_usize accounts layout.payer_index = .ok payer ∧
      Slice.index_usize accounts layout.system_program_index = .ok system ∧
      payer.is_signer = true := by
  unfold AspisRefine.Pool.Combined30.prepareTrace at computed
  obtain ⟨calls,h,hl⟩ := AspisRefine.Pool.Combined30.collect_inv _
    AspisRefine.Pool.Combined30.Entry.pool initial out _ after computed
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
      have hp := Result.ok_injective h
      have hr := congrArg Prod.snd hp
      have he := core.result.Result.Ok.inj (congrArg Prod.fst hp)
      cases he
      cases hr
      exact ⟨_,_,by assumption,by assumption,payer_requires_signer9 _ _ (by assumption)⟩

set_option pp.fullNames true
set_option pp.piBinderNames true
#check @payer_requires_signer9
#check @refreshed_payer_requires_signer9
#check @nonsigner_cannot_pay9
#check @terminal_computed_payer_signer9
#print axioms payer_requires_signer9
#print axioms refreshed_payer_requires_signer9
#print axioms nonsigner_cannot_pay9
#print axioms terminal_computed_payer_signer9
end AspisRefine.State.Fold9
end
