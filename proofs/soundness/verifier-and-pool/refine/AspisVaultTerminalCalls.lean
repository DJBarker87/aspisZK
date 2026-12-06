import AspisVaultHandlerCalls

namespace AspisRefine.Pool.VaultConfig
open Aeneas Aeneas.Std AspisX2 Logged28

theorem prepared_plan_safe {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (r out : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout,marker,plan,feePlan,created),out)) : SafePlan plan := by
  obtain ⟨master,is_native,markerAccount,payer,system,planned,hm,_,hmarker,hpayer,hsystem,hplan,hcreate⟩ :=
    prepare_terminal_creation_exact inst program accounts inputs rent r out layout marker plan feePlan created h
  exact terminal_plan_safe _ _ _ _ _ _ _ _ _ _ hplan

theorem fee_after_plan_safe (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (withdrawal hasFee is_native : Bool)
    (wplan : Option pair_forest.TerminalWithdrawalPlanV1) (rent : solana_rent.Rent)
    (feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (h : pair_forest.plan_terminal_fee_after_withdrawal_v1 program accounts masterAccount master
      request start hints withdrawal hasFee is_native wplan rent = .ok (.Ok feePlan)) :
    SafePlan feePlan := by
  unfold pair_forest.plan_terminal_fee_after_withdrawal_v1 at h
  accepted_steps h
  all_goals
    first
    | (have he := core.result.Result.Ok.inj (Result.ok_injective h)
       cases he; intro p hp; cases hp
       all_goals
         have hs := terminal_fee_plan_safe _ _ _ _ _ _ _ _ _ _ _ (by assumption)
         have hg := hs _ rfl
         exact hg)
    | (have he := core.result.Result.Ok.inj (Result.ok_injective h)
       cases he; intro p hp; cases hp)
    | (simp only [bind_ok, Result.ok.injEq, reduceCtorEq,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h)

/-- The returned fee plan, including the reservation-adjusted balances, keeps
the fee transfer instruction produced by the checked planner. -/
theorem prepared_fee_plan_safe {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (rent : solana_rent.Rent) (r out : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent r =
      .ok (.Ok (layout,marker,plan,feePlan,created),out)) : SafePlan feePlan := by
  unfold pair_forest.prepare_terminal_marker_v1 at h
  simp only [core.convert.FromSame] at h
  layout_steps h
  all_goals
    first
    | (have he := core.result.Result.Ok.inj (congrArg Prod.fst (Result.ok_injective h))
       cases he
       have hf := ‹pair_forest.plan_terminal_fee_after_withdrawal_v1 _ _ _ _ _ _ _ _ _ _ _ _ =
         Result.ok (core.result.Result.Ok _)›
       exact fee_after_plan_safe _ _ _ _ _ _ _ _ _ _ _ _ _ hf)
    | (simp only [bind_ok, Result.ok.injEq, Prod.mk.injEq, reduceCtorEq, false_and,
        core.convert.FromSame,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
       obtain ⟨h1,-⟩ := h; subst h1
       have hb := ‹Aeneas.Std.bind _ (fun v => Result.ok (core.result.Result.Err v)) = _›
       simp only [bind_ok, Result.ok.injEq, reduceCtorEq] at hb)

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
      let rest ← mkAppM ``Prod.snd #[rest]
      let feePlan ← mkAppM ``Prod.fst #[rest]
      let created ← mkAppM ``Prod.snd #[rest]
      let out ← mkAppM ``Prod.snd #[ret]
      let args := lhs.getAppArgs
      let target := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
      let thm := if target.isAppOf ``SafePlan &&
          !(← isDefEq target.getAppArgs[0]! plan) then ``prepared_fee_plan_safe
        else ``prepared_plan_safe
      let proof ← mkAppM thm
        (args.extract 1 args.size ++ #[out,layout,marker,plan,feePlan,created,mkFVar d.fvarId])
      closeMainGoal `prepared_good proof
      return
    catch _ => saved.restore
  throwError "no successful preparation equation"

macro "terminal_good" : tactic => `(tactic|
  (repeat' first | assumption | source_chain | system_good | token_good | prepared_good))

open Lean Meta Elab Tactic in
/-- The stuck head variable of a chain of pair projections, reading through
literal pairs. -/
partial def peelPairProj (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  match e with
  | .proj _ i e' =>
    let b ← peelPairProj e'
    if b.isAppOf ``Prod.mk then peelPairProj (b.getAppArgs[2 + i]!) else return b
  | _ =>
    if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then
      let b ← peelPairProj e.getAppArgs.back!
      if b.isAppOf ``Prod.mk then
        peelPairProj (b.getAppArgs[if e.isAppOf ``Prod.fst then 2 else 3]!)
      else return b
    else return e

open Lean Meta Elab Tactic in
elab "terminal_bind_match" h:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getFVarId h).getDecl).type).consumeMData
  let lhs := t.getAppArgs[1]!
  for arg in (#[lhs] ++ lhs.getAppArgs) do
    if let some app ← matchMatcherApp? arg true then
      for disc in app.discrs do
        let base ← peelPairProj (← instantiateMVars disc)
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

/-- The host-generic terminal handler preserves the log invariant. -/
theorem safe_terminal_with_host {R H : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent)
    (initial final : R × List (CallRecord R)) (host hostOut : H)
    (answer : core.result.Result Unit solana_program_error.ProgramError)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 (logged inst) hostInst program accounts
      data slot rent initial host = .ok (answer,final,hostOut)) (hi : GoodLog initial) : GoodLog final := by
  unfold pair_forest.process_pair_forest_terminal_with_host_v1 at h
  simp only [bind_tc_eq,Aeneas.Std.bind_assoc,Aeneas.Std.uncurry,bind_ok] at h
  terminal_trace_steps h
  all_goals
    have he := Result.ok_injective h
    cases he
    terminal_good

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
  unfold pair_forest.process_pair_forest_terminal_v1 at h
  obtain ⟨⟨a,rt,host⟩,hc,h⟩ := bind_ok_inv _ _ _ h
  have he := Result.ok_injective h
  cases he
  exact safe_terminal_with_host inst _ program accounts data slot rent initial _ () _ _ hc hi

#check @prepared_plan_safe
#print axioms prepared_plan_safe
#check @safe_terminal_with_host
#print axioms safe_terminal_with_host
#check @safe_pair_forest_process_pair_forest_terminal_v1
#print axioms safe_pair_forest_process_pair_forest_terminal_v1
end AspisRefine.Pool.VaultConfig
