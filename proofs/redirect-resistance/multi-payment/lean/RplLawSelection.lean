import ProgramFiniteBind
import RplWeightedFiberCore

/-! The invariant-selector core applies to the actual finite list law, including
nonuniform laws of dependent attempt records. -/
noncomputable section
namespace ManySpend.FiniteLaw
open HonestCall
open scoped BigOperators
open Classical
set_option autoImplicit false

theorem listExpect_finset_sum {T K : Type} (xs : List (T × ℚ))
    (ks : Finset K) (f : K → T → ℚ) :
    listExpect xs (fun x => ∑ k ∈ ks, f k x) = ∑ k ∈ ks, listExpect xs (f k) := by
  induction xs with
  | nil => simp only [listExpect, List.map_nil, List.sum_nil, Finset.sum_const_zero]
  | cons z xs ih =>
    simp only [listExpect, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [Finset.mul_sum, Finset.sum_add_distrib]

theorem expectation_finset_sum {T K : Type} (law : Law T)
    (ks : Finset K) (f : K → T → ℚ) :
    expectation law (fun x => ∑ k ∈ ks, f k x) = ∑ k ∈ ks, expectation law (f k) :=
  listExpect_finset_sum law.weights ks f

theorem expectation_selected {T K : Type} [Fintype K] (law : Law T)
    (key : T → K) (move : K → T → T)
    (mass : ∀ k test, expectation law (fun x => test (move k x)) = expectation law test)
    (keep : ∀ k x, key (move k x) = key x) (test : T → ℚ) :
    expectation law (fun x => test (move (key x) x)) = expectation law test :=
  ManySpend.RplFiber.selected_expectation (expectation law)
    (fun f => expectation_finset_sum law Finset.univ f) key move mass keep test

end ManySpend.FiniteLaw
end
#print axioms ManySpend.FiniteLaw.listExpect_finset_sum
#print axioms ManySpend.FiniteLaw.expectation_selected
