import Mathlib.Algebra.BigOperators.Field

/-! Glue mass-preserving maps along a finite invariant selector, for a weighted
law functional. Uniformity of the whole dependent record is not assumed. -/
namespace ManySpend.RplFiber
noncomputable section
open Classical
open scoped BigOperators
set_option autoImplicit false
variable {X K : Type} [Fintype K]

theorem selected_expectation (expect : (X → ℚ) → ℚ)
    (sum_expect : ∀ f : K → X → ℚ,
      expect (fun x => ∑ k, f k x) = ∑ k, expect (f k))
    (key : X → K) (move : K → X → X)
    (mass : ∀ k test, expect (fun x => test (move k x)) = expect test)
    (keep : ∀ k x, key (move k x) = key x) (test : X → ℚ) :
    expect (fun x => test (move (key x) x)) = expect test := by
  calc
    _ = expect (fun x => ∑ k, if key x = k then test (move k x) else 0) := by
      congr 1
      funext x
      simp
    _ = ∑ k, expect (fun x => if key x = k then test (move k x) else 0) := sum_expect _
    _ = ∑ k, expect (fun x => if key x = k then test x else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      simpa only [keep] using mass k (fun x => if key x = k then test x else 0)
    _ = expect (fun x => ∑ k, if key x = k then test x else 0) := (sum_expect _).symm
    _ = _ := by
      congr 1
      funext x
      simp
end
end ManySpend.RplFiber
#print axioms ManySpend.RplFiber.selected_expectation
