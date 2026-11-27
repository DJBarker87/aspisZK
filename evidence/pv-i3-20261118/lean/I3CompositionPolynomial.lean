import I3CompositionFolds
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem weightedFoldPolynomial_eval (theta : QM31Exact) (n : Nat) (initial : Polynomial QM31Exact)
    (coeff : Nat → Polynomial QM31Exact) (x : QM31Exact) :
    (weightedFoldPolynomial theta n initial coeff).eval x=
      initial.eval x*theta^n+∑ i ∈ Finset.range n, (coeff i).eval x*theta^i := by
  simp only [weightedFoldPolynomial,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_finsetSum]

def compositionPolynomial (theta : QM31Exact) (copy : Polynomial QM31Exact)
    (semantic poseidon : Nat → Polynomial QM31Exact) :=
  weightedFoldPolynomial theta 4 (weightedFoldPolynomial theta 24 copy semantic) poseidon

theorem compositionPolynomial_degree (theta : QM31Exact) (copy : Polynomial QM31Exact)
    (semantic poseidon : Nat → Polynomial QM31Exact) (d : Nat)
    (hc : copy.natDegree≤d) (hs : ∀ i, i<24 → (semantic i).natDegree≤d)
    (hp : ∀ i, i<4 → (poseidon i).natDegree≤d) :
    (compositionPolynomial theta copy semantic poseidon).natDegree≤d :=
  weightedFoldPolynomial_degree theta 4 d _ _ (weightedFoldPolynomial_degree theta 24 d _ _ hc hs) hp

theorem composition_folds_polynomial (platform : I1.PlatformWord64)
    (semantic : Array aspis_core.field.QM31 24#usize) (poseidon : Array aspis_core.field.QM31 4#usize)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (theta : QM31Exact)
    (initial middle out : aspis_core.field.QM31)
    (hs : ∀ y ∈ semantic.val, CanonQM31 y) (hp : ∀ y ∈ poseidon.val, CanonQM31 y)
    (ht : PreparedQ prepared theta) (ci : CanonQM31 initial)
    (copy : Polynomial QM31Exact) (ps pp : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ei : copy.eval x=absQM31 initial)
    (es : ∀ i, i<24 → (ps i).eval x=absQM31 semantic[i]!)
    (ep : ∀ i, i<4 → (pp i).eval x=absQM31 poseidon[i]!)
    (run0 : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0 semantic prepared initial 24#usize=ok middle)
    (run1 : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1 poseidon prepared middle 4#usize=ok out) :
    CanonQM31 out ∧ absQM31 out=(compositionPolynomial theta copy ps pp).eval x := by
  obtain ⟨co,eo⟩ := composition_folds_readback platform semantic poseidon prepared theta initial middle out hs hp ht ci run0 run1
  have sums : ∑ i ∈ Finset.range 24, (ps i).eval x*theta^i =
      ∑ i ∈ Finset.range 24, absQM31 semantic[i]!*theta^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [es i (Finset.mem_range.mp hi)]
  have sump : ∑ i ∈ Finset.range 4, (pp i).eval x*theta^i =
      ∑ i ∈ Finset.range 4, absQM31 poseidon[i]!*theta^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [ep i (Finset.mem_range.mp hi)]
  refine ⟨co,?_⟩
  rw [eo]
  simp only [compositionPolynomial,weightedFoldPolynomial_eval,ei,sums,sump]

#print axioms weightedFoldPolynomial_eval
#print axioms compositionPolynomial_degree
#print axioms composition_folds_polynomial
end I3
