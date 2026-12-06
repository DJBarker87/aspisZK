import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card

/-! A finite, table-dependent permutation needs to preserve only the selected
fibre. It need not preserve all the other fibres under every candidate map. -/
namespace ManySpend.RplFiber
noncomputable section
open Classical
open scoped BigOperators
variable {X K : Type}

/-- Equal selection keys choose equal permutations; the chosen permutation
preserves the key at its own input. These two local facts imply injectivity. -/
theorem selected_injective (key : X → K) (e : X → X ≃ X)
    (same : ∀ x y, key x = key y → e x = e y)
    (keep : ∀ x, key (e x x) = key x) :
    Function.Injective (fun x => e x x) := by
  intro x y h
  have hk : key x = key y := (keep x).symm.trans ((congrArg key h).trans (keep y))
  have he := same x y hk
  change e x x = e y y at h
  rw [he] at h
  exact (e y).injective h

/-- On a finite space, the locally selected injection is a permutation. -/
def selectedPerm [Finite X] (key : X → K) (e : X → X ≃ X)
    (same : ∀ x y, key x = key y → e x = e y)
    (keep : ∀ x, key (e x x) = key x) : X ≃ X :=
  Equiv.ofBijective (fun x => e x x) (selected_injective key e same keep).bijective_of_finite

theorem selected_sum [Fintype X] (key : X → K) (e : X → X ≃ X)
    (same : ∀ x y, key x = key y → e x = e y)
    (keep : ∀ x, key (e x x) = key x) (test : X → ℚ) :
    ∑ x, test (e x x) = ∑ x, test x :=
  Equiv.sum_comp (selectedPerm key e same keep) test

/-- Reindexing retains arbitrary tests jointly on the unchanged key. -/
theorem selected_joint_sum [Fintype X] (key : X → K) (e : X → X ≃ X)
    (same : ∀ x y, key x = key y → e x = e y)
    (keep : ∀ x, key (e x x) = key x) (test : K → X → ℚ) :
    ∑ x, test (key x) (e x x) = ∑ x, test (key x) x := by
  simpa only [keep] using selected_sum key e same keep (fun x => test (key x) x)
end
end ManySpend.RplFiber
#print axioms ManySpend.RplFiber.selected_injective
#print axioms ManySpend.RplFiber.selectedPerm
#print axioms ManySpend.RplFiber.selected_sum
#print axioms ManySpend.RplFiber.selected_joint_sum
