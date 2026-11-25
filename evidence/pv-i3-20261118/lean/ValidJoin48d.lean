import ValidJoin48b
noncomputable section
namespace I3
open AspisV8R15.ExactTowerBase
open Aeneas Aeneas.Std ProverAspis PVQM31 Polynomial
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

/-- A scalar projection of a fold whose step only adds its own contribution.
The initial value is arbitrary, so no concrete registry is reduced. -/
theorem fold_project48 {α β F : Type} [AddCommMonoid F]
    (xs : List α) (step : β → α → β) (project : β → F) (term : α → F)
    (hstep : ∀ st a, project (step st a) = project st + term a) (st : β) :
    project (xs.foldl step st) = project st + (xs.map term).sum := by
  induction xs generalizing st with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldl_cons, ih, hstep, List.map_cons, List.sum_cons, add_assoc]

/-- Descriptor-corresponding folds may be compared without expanding either
fixed table. ADDED hstep is the explicit local step correspondence. -/
theorem folds_match48 {α β S T : Type} (rel : α → β → Prop)
    (project : S → T) (left : S → α → S) (right : T → β → T)
    (xs : List α) (ys : List β) (h : List.Forall₂ rel xs ys)
    (added_step48 : ∀ a b, rel a b → ∀ st, project (left st a) = right (project st) b)
    (st : S) : project (xs.foldl left st) = ys.foldl right (project st) := by
  induction h generalizing st with
  | nil => rfl
  | @cons a b xs ys hab h ih =>
    simp only [List.foldl_cons]
    rw [ih, added_step48 a b hab st]

#print axioms fold_project48
#print axioms folds_match48

run_cmd do
  let env ← Lean.getEnv
  for (n, _) in env.constants.toList do
    let s := n.toString
    if (s.startsWith "List." && (s.contains "take" || s.contains "foldl") &&
        !s.contains "_proof" && !s.contains "_aux" && !s.contains "_match") ||
        (s.startsWith "Finset." && s.contains "sum_range" && s.contains "Fin") then
      Lean.logInfo m!"{n}"
end I3
