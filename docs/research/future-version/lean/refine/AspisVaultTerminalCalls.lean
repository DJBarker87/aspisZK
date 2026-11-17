import AspisVaultHandlerCalls

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

theorem prepared_plan_safe {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (r out : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout,marker,plan,created),out)) : SafePlan plan := by
  obtain ⟨master,markerAccount,payer,system,planned,hm,hmarker,hpayer,hsystem,hplan,hcreate⟩ :=
    prepare_terminal_creation_exact inst program accounts inputs rent r out layout marker plan created h
  exact terminal_plan_safe _ _ _ _ _ _ _ _ hplan

open Lean Meta Elab Tactic in
elab "prepared_good" : tactic => withMainContext do
  for d in ← getLCtx do
    let t := (← instantiateMVars d.type).consumeMData
    unless t.isAppOf ``Eq do continue
    let lhs := t.getAppArgs[1]!
    let rhs := t.getAppArgs[2]!
    unless lhs.isAppOf ``pair_forest.prepare_terminal_marker_v1 && rhs.isAppOf ``Aeneas.Std.Result.ok do continue
    let saved ← saveState
    try
      let ret := rhs.getAppArgs.back!
      let answer ← mkAppM ``Prod.fst #[ret]
      let answer ← withReducible (whnf answer)
      unless answer.isAppOf ``core.result.Result.Ok do saved.restore; continue
      let ready := answer.getAppArgs.back!
      let layout ← mkAppM ``Prod.fst #[ready]
      let rest ← mkAppM ``Prod.snd #[ready]
      let marker ← mkAppM ``Prod.fst #[rest]
      let rest ← mkAppM ``Prod.snd #[rest]
      let plan ← mkAppM ``Prod.fst #[rest]
      let created ← mkAppM ``Prod.snd #[rest]
      let out ← mkAppM ``Prod.snd #[ret]
      let args := lhs.getAppArgs
      let proof ← mkAppM ``prepared_plan_safe
        (args.extract 1 args.size ++ #[out,layout,marker,plan,created,mkFVar d.fvarId])
      closeMainGoal `prepared_good proof
      return
    catch _ => saved.restore
  throwError "no successful preparation equation"

macro "terminal_good" : tactic => `(tactic|
  (repeat' first | assumption | source_chain | system_good | token_good | prepared_good))

open Lean Meta Elab Tactic in
elab "terminal_bind_match" h:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getFVarId h).getDecl).type).consumeMData
  let lhs := t.getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throwError "not bind"
  for arg in lhs.getAppArgs do
    if let some app ← matchMatcherApp? arg true then
      for disc in app.discrs do
        let mut base := (← withReducible (whnf disc)).consumeMData
        for _ in [0:8] do
          match base with
          | .proj _ _ e => base := e
          | _ =>
            if base.isAppOf ``Prod.fst || base.isAppOf ``Prod.snd then
              base := base.getAppArgs.back!
        if base.isFVar then
          let ds ← Term.exprToSyntax base
          evalTactic (← `(tactic| cases ($ds)))
          return
  throwError "no bind-head source matcher"

macro "terminal_trace_steps" h:ident : tactic => `(tactic|
  repeat' first
  | (fail_if_no_progress simp only [bind_tc_eq,Aeneas.Std.bind_assoc,Aeneas.Std.uncurry,bind_ok] at $h:ident)
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_try $h
  | terminal_bind_match $h
  | (guard_source_bind $h; obtain ⟨x,hx,$h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

/-- ASQ8's complete returned Pool-runtime log, with either returned Solana
result. The verifier uses the separate terminal-host interface. -/
theorem safe_pair_forest_process_pair_forest_terminal_v1 {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R))
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_terminal_v1 (logged inst) program accounts data slot rent initial =
      .ok (answer,final)) (hi : GoodLog initial) : GoodLog final := by
  unfold pair_forest.process_pair_forest_terminal_v1
    pair_forest.process_pair_forest_terminal_with_host_v1 at h
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc,Aeneas.Std.uncurry,bind_ok] at h
  terminal_trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    terminal_good

#check @prepared_plan_safe
#print axioms prepared_plan_safe
#check @safe_pair_forest_process_pair_forest_terminal_v1
#print axioms safe_pair_forest_process_pair_forest_terminal_v1
end AspisRefine.Pool.VaultConfig
