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
  evalTactic (← `(tactic| simp only [core.convert.FromSame.from,bind_tc_eq,lift,bind_ok,Aeneas.Std.bind_assoc] at $h:ident))
  withMainContext do
    let after := (← (← getFVarId h).getDecl).type
    if before == after then throwError "no pure bind reduction"

macro "accepted_steps24" h:ident : tactic => `(tactic|
  repeat' first
  | source_pure_bind24 $h
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | source_product24 $h
  | source_try $h
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | source_if $h
  | source_match $h
  | contradiction)

end AspisRefine.BorrowFix24
