import RplFiniteTaskSwap
import RplSelectedFiberCore

/-! Finite task swaps as permutations, including task lists selected from the
input table. Selection invariance is required only on the selected fibre. -/
noncomputable section
open Classical
namespace ManySpend.Rpl
open ManySpend.RplCoupling ManySpend.RplOrdered V1Close
open AspisV8R19.SourceDuplexStep AspisV8R19.DuplexFrames
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000

private def reversePerm {T X : Type} (step : T → _root_.Equiv X X) : List T → _root_.Equiv X X
  | [] => Equiv.refl _
  | a :: rest => (reversePerm step rest).trans (step a)

private theorem reversePerm_apply {T X : Type} (step : T → _root_.Equiv X X)
    (tasks : List T) (x : X) :
    reversePerm step tasks x = reverseApply (fun a => step a) tasks x := by
  induction tasks with
  | nil => rfl
  | cons a rest ih =>
    change step a (reversePerm step rest x) = step a (reverseApply (fun a => step a) rest x)
    rw [ih]

/-- The existing concrete finite map has an inverse, even on repeated tasks. -/
def finiteTasksPerm (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : ∀ a ∈ tasks, a.target ∉ a.dependencies) :
    _root_.Equiv (FiniteTable D C) (FiniteTable D C) :=
  reversePerm (fun a : {a // a ∈ tasks} => finiteTaskPerm D C blocked a.val
    (targets a.val a.property) (cover a.val a.property) (separate a.val a.property)) tasks.attach

theorem finiteTasksPerm_apply (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : List Task) (targets : ∀ a ∈ tasks, a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : ∀ a ∈ tasks, a.target ∉ a.dependencies) (t : FiniteTable D C) :
    finiteTasksPerm D C blocked tasks targets cover separate t =
      finiteTaskSwap D C blocked tasks targets cover t := by
  unfold finiteTasksPerm
  rw [reversePerm_apply]
  rfl

theorem finiteTasksPerm_congr (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks tasks' : List Task) (h : tasks = tasks')
    (targets : ∀ a ∈ tasks, a.target ∈ C) (targets' : ∀ a ∈ tasks', a.target ∈ C)
    (cover : ∀ a ∈ tasks, ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (cover' : ∀ a ∈ tasks', ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : ∀ a ∈ tasks, a.target ∉ a.dependencies)
    (separate' : ∀ a ∈ tasks', a.target ∉ a.dependencies) :
    finiteTasksPerm D C blocked tasks targets cover separate =
      finiteTasksPerm D C blocked tasks' targets' cover' separate' := by
  subst tasks'
  rfl

/-- A genuinely table-dependent task choice preserves uniform mass if the
chosen swap preserves that choice. No frozen-list shortcut is used here. -/
theorem selectedFiniteTaskSwap_mass (D : Finset Bytes) (C : Finset Slot) (blocked : Finset ↥D)
    (tasks : FiniteTable D C → List Task)
    (targets : ∀ t a, a ∈ tasks t → a.target ∈ C)
    (cover : ∀ t a, a ∈ tasks t → ∀ tr : ↥C → State, taskAddress a (finiteSeed C tr) ∈ D)
    (separate : ∀ t a, a ∈ tasks t → a.target ∉ a.dependencies)
    (keep : ∀ t, tasks (finiteTaskSwap D C blocked (tasks t) (targets t) (cover t) t) = tasks t)
    (test : FiniteTable D C → ℚ) :
    (∑ t, test (finiteTaskSwap D C blocked (tasks t) (targets t) (cover t) t)) /
      Fintype.card (FiniteTable D C) = (∑ t, test t) / Fintype.card (FiniteTable D C) := by
  congr 1
  have h := ManySpend.RplFiber.selected_sum tasks
    (fun t => finiteTasksPerm D C blocked (tasks t) (targets t) (cover t) (separate t))
    (fun x y h => finiteTasksPerm_congr D C blocked _ _ h _ _ _ _ _ _)
    (fun t => by simpa only [finiteTasksPerm_apply] using keep t) test
  simpa only [finiteTasksPerm_apply] using h

end ManySpend.Rpl
end
#print axioms ManySpend.Rpl.finiteTasksPerm
#print axioms ManySpend.Rpl.finiteTasksPerm_apply
#print axioms ManySpend.Rpl.finiteTasksPerm_congr
#print axioms ManySpend.Rpl.selectedFiniteTaskSwap_mass
