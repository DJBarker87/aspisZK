import AspisPoolSourceSteps

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2

open Lean Meta Elab Tactic in
elab "guard_source_bind" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let t ← instantiateMVars decl.type
  let lhs := t.getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do
    throwError "source is not a bind"

open Lean Meta Elab Tactic in
elab "guard_source_ok" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let t ← instantiateMVars decl.type
  unless t.getAppArgs[1]!.isAppOf ``Aeneas.Std.Result.ok do
    throwError "source is not ok"

open Lean Meta Elab Tactic in
elab "source_head" h:ident : tactic => withMainContext do
  let fv ← getFVarId h
  liftMetaTactic fun goal => do
    let decl ← fv.getDecl
    let args := decl.type.getAppArgs
    let old := args[1]!
    let lhs ← match old with
      | .letE _ _ v body _ => pure (body.instantiate1 v)
      | _ => do
        let beta := old.headBeta
        if beta != old then pure beta
        else if let some app ← matchMatcherApp? old true then
          let ds ← app.discrs.mapM fun d => withReducible (whnf d)
          if ds != app.discrs then pure ({ app with discrs := ds }.toExpr)
          else if let some red ← reduceRecMatcher? old then pure red
          else throwError "symbolic matcher head"
        else if let some red ← reduceProj? old then pure red
        else if let some red ← reduceRecMatcher? old then pure red
        else if old.isAppOf ``core.result.Result.map_err ||
            old.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch ||
            old.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual ||
            old.isAppOf ``Aeneas.Std.lift || old.isAppOf ``Prod.casesOn || old.isAppOf ``Aeneas.Std.uncurry then
          let some red ← unfoldDefinition? old | throwError "no head definition"
          pure red
        else throwError "head is stable: {old.getAppFn}"
    if lhs == old then throwError "no head let or beta redex"
    let newType ← mkEq lhs args[2]!
    if newType == decl.type then throwError "source head unchanged"
    return [← goal.changeLocalDecl fv newType]

open Lean Meta Elab Tactic in
elab "guard_source_if" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  unless decl.type.getAppArgs[1]!.isAppOf ``ite do
    throwError "source is not an if"

open Lean Meta Elab Tactic in
elab "source_if" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let lhs := decl.type.getAppArgs[1]!
  unless lhs.isAppOf ``ite do throwError "source is not an if"
  let c := lhs.getAppArgs[1]!
  if c.isAppOf ``Eq && c.getAppArgs[1]!.isFVar && c.getAppArgs[0]! == mkConst ``Bool then
    let bs ← Term.exprToSyntax c.getAppArgs[1]!
    evalTactic (← `(tactic| (cases ($bs) <;> simp only [Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false] at $h:ident)))
    return
  let cond ← Term.exprToSyntax lhs.getAppArgs[1]!
  evalTactic (← `(tactic| (
    by_cases hc : $cond <;> first
    | rw [ite_eq_left hc] at $h:ident
    | rw [ite_eq_right hc] at $h:ident)))

open Lean in
private partial def sourceDiscrBase : Expr → Option Expr
  | e@(.fvar _) => some e
  | .proj _ _ e => sourceDiscrBase e
  | .mdata _ e => sourceDiscrBase e
  | e => if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then
      sourceDiscrBase e.getAppArgs.back! else none

open Lean Meta Elab Tactic in
elab "source_match" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let lhs := decl.type.getAppArgs[1]!
  let some app ← matchMatcherApp? lhs true | throwError "no head matcher"
  let some d := app.discrs.findSome? sourceDiscrBase | throwError "no symbolic discriminant"
  let ds ← Term.exprToSyntax d
  evalTactic (← `(tactic| cases ($ds)))

open Lean Meta Elab Tactic in
elab "source_try" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let lhs := decl.type.getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do
    throwError "not a bind"
  let args := lhs.getAppArgs
  if args.any (fun p => p.isAppOf ``core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual) then
    evalTactic (← `(tactic| unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at $h:ident))
    return
  let mut disc : Option Expr := none
  for pred in args do
    if pred.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      disc := some pred.getAppArgs.back!
    else if let some m ← matchMatcherApp? pred true then
      for d in m.discrs do
        if d.isFVar then disc := some d
  let some d := disc | throwError "not a try matcher"
  let ds ← Term.exprToSyntax d
  evalTactic (← `(tactic| (cases ($ds) <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    bind_ok] at $h:ident)))

/-- A failed source branch cannot be part of an accepted execution. -/
macro "accepted_steps" h:ident : tactic => `(tactic|
  repeat' first
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

end AspisRefine.Pool
