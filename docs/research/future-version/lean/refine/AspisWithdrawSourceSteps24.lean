import AspisWithdrawStages24

/-! Source inversion with explicit product elimination at runtime boundaries.
This splits the returned tuple before analysing its Result projection. -/
namespace AspisRefine.BorrowFix24
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool

open Lean in
private partial def productBase24 : Expr → Option Expr
  | .proj _ _ e => productBase24 e
  | .mdata _ e => productBase24 e
  | e@(.fvar _) => some e
  | e => if e.isAppOf ``Prod.fst || e.isAppOf ``Prod.snd then productBase24 e.getAppArgs.back! else none

open Lean Meta Elab Tactic in
elab "source_product24" h:ident : tactic => withMainContext do
  let decl ← (← getFVarId h).getDecl
  let lhs := decl.type.getAppArgs[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throwError "not a bind"
  let mut selected : Option Expr := none
  for pred in lhs.getAppArgs do
    let mut disc : Option Expr := none
    if pred.isAppOf ``core.result.Result.Insts.CoreOpsTry.branch then
      disc := some pred.getAppArgs.back!
    else if let some app ← matchMatcherApp? pred true then
      disc := app.discrs.find? (fun d => !d.isFVar)
    if let some d := disc then
      if !d.isFVar then
        if let some base := productBase24 d then selected := some base
  let some base := selected | throwError "no product discriminant"
  let t ← whnf (← inferType base)
  unless t.isAppOf ``Prod do throwError "discriminant base is not a product"
  let ds ← Term.exprToSyntax base
  evalTactic (← `(tactic| cases ($ds)))

open Lean Meta Elab Tactic in
elab "source_pure_bind24" h:ident : tactic => withMainContext do
  let before := (← (← getFVarId h).getDecl).type
  evalTactic (← `(tactic| simp only [core.convert.FromSame.from,bind_ok] at $h:ident))
  withMainContext do
    let after := (← (← getFVarId h).getDecl).type
    if before == after then throwError "no pure bind reduction"

open Lean Meta Elab Tactic in
elab "source_pure_predecessor24" h:ident : tactic => withMainContext do
  let fv ← getFVarId h
  let decl ← fv.getDecl
  let args := decl.type.getAppArgs
  let lhs := args[1]!
  unless lhs.isAppOf ``Aeneas.Std.bind || lhs.isAppOf ``Bind.bind do throwError "not bind"
  let mut changed := false
  let mut newArgs := lhs.getAppArgs
  for i in [:newArgs.size] do
    let p := newArgs[i]!
    if p.isAppOf ``Aeneas.Std.bind || p.isAppOf ``Bind.bind then
      let red ← withReducible (whnf p)
      if red != p then
        newArgs := newArgs.set! i red
        changed := true
  unless changed do throwError "no pure predecessor"
  let newType ← mkEq (mkAppN lhs.getAppFn newArgs) args[2]!
  liftMetaTactic fun goal => return [← goal.changeLocalDecl fv newType]

macro "accepted_steps24" h:ident : tactic => `(tactic|
  repeat' first
  | source_pure_bind24 $h
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_pure_predecessor24 $h
  | source_product24 $h
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

end AspisRefine.BorrowFix24
