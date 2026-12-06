import Mathlib.Algebra.BigOperators.Field

/-! Glue permutations selected by untouched data, without assuming that the
selection is independent of the table. Useful for the selected-attempt and
salt fibres of a finite tree-label coupling. -/
namespace ManySpend.RplFiber
noncomputable section
open Classical
open scoped BigOperators
variable {X K : Type}

/-- A family of permutations preserving the selection data glues to one
permutation even when selection depends on the original table. -/
def glue (key : X → K) (e : K → X ≃ X)
    (keep : ∀ k x, key (e k x) = key x) : X ≃ X where
  toFun x := e (key x) x
  invFun y := (e (key y)).symm y
  left_inv x := by
    dsimp only
    rw [keep (key x) x, Equiv.symm_apply_apply]
  right_inv y := by
    dsimp only
    have h : key ((e (key y)).symm y) = key y := by
      simpa only [Equiv.apply_symm_apply] using (keep (key y) ((e (key y)).symm y)).symm
    rw [h, Equiv.apply_symm_apply]

theorem glue_key (key : X → K) (e : K → X ≃ X)
    (keep : ∀ k x, key (e k x) = key x) (x : X) :
    key (glue key e keep x) = key x := keep (key x) x

theorem glue_sum [Fintype X] (key : X → K) (e : K → X ≃ X)
    (keep : ∀ k x, key (e k x) = key x) (test : X → ℚ) :
    ∑ x, test (e (key x) x) = ∑ x, test x :=
  Equiv.sum_comp (glue key e keep) test

/-- The same reindexing keeps any event on the untouched selection data. -/
theorem glue_joint_sum [Fintype X] (key : X → K) (e : K → X ≃ X)
    (keep : ∀ k x, key (e k x) = key x) (test : K → X → ℚ) :
    ∑ x, test (key x) (e (key x) x) = ∑ x, test (key x) x := by
  have h := glue_sum key e keep (fun x => test (key x) x)
  simpa only [keep] using h

end
end ManySpend.RplFiber
#print axioms ManySpend.RplFiber.glue
#print axioms ManySpend.RplFiber.glue_key
#print axioms ManySpend.RplFiber.glue_sum
#print axioms ManySpend.RplFiber.glue_joint_sum
