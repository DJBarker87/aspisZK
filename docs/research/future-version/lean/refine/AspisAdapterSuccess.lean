import AspisAdapterValidate

namespace AspisRefine.Adapter
open Aeneas Aeneas.Std AspisX1
open AspisRefine.Relation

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
    let lhs := match old with
      | .letE _ _ v body _ => body.instantiate1 v
      | _ => old.headBeta
    if lhs == old then throwError "no head let or beta redex"
    let newType ← mkEq lhs args[2]!
    if newType == decl.type then throwError "source head unchanged"
    return [← goal.changeLocalDecl fv newType]

/-- A failed source branch cannot be part of an accepted execution. -/
macro "accepted_steps" h:ident : tactic => `(tactic|
  repeat first
  | source_head $h
  | (guard_source_ok $h; solve | (have he := Result.ok_injective $h; cases he))
  | (guard_source_bind $h; obtain ⟨x, hx, $h⟩ := bind_ok_inv _ _ _ $h)
  | split at $h:ident)

/-- Array comparison is implemented by the Aeneas library, not an opaque SDK item. -/
theorem array_eq_of_ne_false {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b := by
  change (do let eq ← core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
             Result.ok (!eq)) = .ok false at h
  obtain ⟨eq,he,h⟩ := bind_ok_inv _ _ _ h
  have ht : eq = true := by cases eq <;> simp_all
  subst eq
  have he' : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b) = .ok true := by
    simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice] using he
  have hs := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 (Array.to_slice a) (Array.to_slice b)
    (by intro x y; simp)
  rw [he'] at hs
  have hab : Array.to_slice a = Array.to_slice b := by simpa using hs
  apply Aeneas.Std.Array.ext
  simpa [Array.to_slice] using congrArg Slice.val hab
#print axioms array_eq_of_ne_false
end AspisRefine.Adapter
