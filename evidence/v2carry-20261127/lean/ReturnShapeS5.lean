import ReturnTools

/-! Tactic guards inspect only the immediate return equation. They cannot
unfold an emitted callee while testing whether a proof-search branch applies. -/
namespace I1
open Lean Meta Elab Tactic

elab "guard_bindS5 " h:ident : tactic => withMainContext do
  let id ← getFVarId h
  let ty ← instantiateMVars (← inferType (mkFVar id))
  let .app (.app (.app (.const ``Eq _) _) lhs) _ := ty
    | throwError "expected a return equation"
  let n := lhs.headBeta.getAppFn.constName?
  unless n == some ``Aeneas.Std.bind || n == some ``Bind.bind do
    throwError "not an immediate bind"

elab "guard_retS5 " h:ident : tactic => withMainContext do
  let id ← getFVarId h
  let ty ← instantiateMVars (← inferType (mkFVar id))
  let .app (.app (.app (.const ``Eq _) _) lhs) _ := ty
    | throwError "expected a return equation"
  let n := lhs.headBeta.getAppFn.constName?
  unless n.any (fun n => ["Aeneas.Std.Result.ret", "Aeneas.Std.ok", "Aeneas.Std.Result.ok"].contains n.toString) do
    throwError "not an immediate return"
end I1
