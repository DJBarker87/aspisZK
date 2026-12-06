import SourceBase

namespace PVSim.SourceGuard
open Aeneas Aeneas.Std Result ProverAspis

/-- Inversion of an actual successful native bind. -/
theorem native_bind_return {A B : Type} (r : Result A) (f : A → Result B) (b : B)
    (h : (do let a ← r; f a) = ok b) : ∃ a, r = ok a ∧ f a = ok b := by
  cases r with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

open Lean Elab Tactic Meta in
elab "split_native_pair" : tactic => withMainContext do
  for decl in (← getLCtx) do
    let ty ← whnf decl.type
    if ty.isAppOfArity ``Prod 2 then
      let v ← PrettyPrinter.delab (mkFVar decl.fvarId)
      evalTactic (← `(tactic| rcases ($v) with ⟨left, right⟩))
      return
  throwError "no product variable"

open Lean Elab Tactic Meta in
elab "peel_native " h:ident : tactic => withMainContext do
  let hid ← getFVarId h
  let ty ← instantiateMVars (← hid.getType)
  let lhs := ty.getAppArgs[1]!
  let fn := lhs.getAppFn.constName?
  unless fn == some ``Aeneas.Std.bind || fn == some ``Bind.bind do
    throwError "not a native bind"
  let args := lhs.getAppArgs
  if args.size < 2 then throwError "not a native bind"
  let r := args[args.size-2]!
  let rSyntax ← PrettyPrinter.delab r
  evalTactic (← `(tactic|
    obtain ⟨value, call, $h⟩ := native_bind_return $rSyntax _ _ $h))

/-- Ignore the unique Unit payload without adding a return premise. -/
theorem native_unit_return {E : Type} {r : Result (core.result.Result Unit E)} {u : Unit}
    (h : r = ok (core.result.Result.Ok u)) : r = ok (core.result.Result.Ok ()) := by
  cases u
  exact h

#print axioms native_bind_return
#print axioms native_unit_return

end PVSim.SourceGuard
