import Scan
import Lean

namespace I1
open Aeneas Aeneas.Std Result ProverAspis

/-- Exposes only a returning bind, without unfolding its first computation. -/
theorem bind_returns {A B : Type} (r : Result A) (f : A → Result B) (b : B)
    (h : r >>= f = ok b) : ∃ a, r = ok a ∧ f a = ok b := by
  cases r with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis eff k => simp at h
  | div => simp at h

open Lean Meta Elab Tactic in
/-- Guard syntactically: unification must not unfold an emitted callee. -/
elab "peel_bind " h:ident : tactic => withMainContext do
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← inferType (mkFVar fvar))
  let .app (.app (.app (.const ``Eq _) _) lhs) _ := ty
    | throwError "expected an equality"
  let n := lhs.getAppFn.constName?
  unless n == some ``Aeneas.Std.bind || n == some ``Bind.bind do
    throwError "not a syntactic bind"
  evalTactic (← `(tactic| (have exposed := bind_returns _ _ _ $h; clear $h; obtain ⟨_, _, $h⟩ := exposed)))

open Lean Meta Elab Tactic in
/-- Split only an immediate emitted guard or match; never simplify a body. -/
elab "case_return " h:ident : tactic => withMainContext do
  let fvar ← getFVarId h
  let ty ← instantiateMVars (← inferType (mkFVar fvar))
  let .app (.app (.app (.const ``Eq _) _) lhs) _ := ty
    | throwError "expected an equality"
  let lhs := lhs.headBeta
  let mut discrs : _root_.Array Expr := #[]
  if lhs.isAppOfArity ``ite 5 then
    let cond := lhs.getAppArgs[1]!
    let guardName ← mkFreshUserName `return_guard
    liftMetaTactic fun g => do
      let (yes, no) ← g.byCases cond guardName
      return [yes.mvarId, no.mvarId]
    let guard := mkIdent guardName
    let loc ← `(Lean.Parser.Tactic.locationHyp| $h:ident)
    let guardLemma ← `(Lean.Parser.Tactic.simpLemma| $guard:ident)
    evalTactic (← `(tactic| all_goals simp only [$guardLemma] at $loc))
    return
  if let some app ← matchMatcherApp? lhs then
    discrs := app.discrs
  for discr in discrs do
    liftMetaTactic fun g => do
      let (id, g) ← if let .fvar id := discr then pure (id, g) else do
        let (_, vars, next) ← g.generalizeHyp
          #[{ expr := discr, xName? := some `discriminant, hName? := some `discriminant_eq }] #[fvar]
        pure (vars[0]!, next)
      let subgoals ← g.cases id
      return subgoals.toList.map (·.mvarId)
    return

  throwError "no immediate variable guard or match"

#print axioms bind_returns
end I1

