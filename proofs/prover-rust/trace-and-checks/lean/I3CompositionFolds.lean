import I3PreparedHorner
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def weightedFoldPolynomial (theta : QM31Exact) (n : Nat) (initial : Polynomial QM31Exact)
    (coeff : Nat → Polynomial QM31Exact) : Polynomial QM31Exact :=
  initial*C (theta^n)+∑ i ∈ Finset.range n, coeff i*C (theta^i)

theorem weightedFoldPolynomial_degree (theta : QM31Exact) (n d : Nat)
    (initial : Polynomial QM31Exact) (coeff : Nat → Polynomial QM31Exact)
    (hi : initial.natDegree≤d) (hc : ∀ i, i<n → (coeff i).natDegree≤d) :
    (weightedFoldPolynomial theta n initial coeff).natDegree≤d := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_mul_le.trans (by simpa using hi)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    exact Polynomial.natDegree_mul_le.trans (by simpa using hc i (Finset.mem_range.mp hi))

theorem composition_folds_readback (platform : I1.PlatformWord64)
    (semantic : Array aspis_core.field.QM31 24#usize) (poseidon : Array aspis_core.field.QM31 4#usize)
    (prepared : aspis_core.field.PreparedQm31Multiplier) (theta : QM31Exact)
    (initial middle out : aspis_core.field.QM31)
    (hs : ∀ y ∈ semantic.val, CanonQM31 y) (hp : ∀ y ∈ poseidon.val, CanonQM31 y)
    (ht : PreparedQ prepared theta) (ci : CanonQM31 initial)
    (run0 : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop0 semantic prepared initial 24#usize=ok middle)
    (run1 : aspis_statement.pool_v1.pair_forest_semantic_terminal.composition_parts_loop1 poseidon prepared middle 4#usize=ok out) :
    CanonQM31 out ∧ absQM31 out=
      (absQM31 initial*theta^24+∑ i ∈ Finset.range 24, absQM31 semantic[i]!*theta^i)*theta^4+
        ∑ i ∈ Finset.range 4, absQM31 poseidon[i]!*theta^i := by
  change loop (fun s => preparedHornerBody semantic prepared s.1 s.2) (initial,24#usize)=ok middle at run0
  change loop (fun s => preparedHornerBody poseidon prepared s.1 s.2) (middle,4#usize)=ok out at run1
  obtain ⟨cm,em⟩ := prepared_horner_readback platform semantic prepared theta initial middle 24#usize hs ht ci (by decide) run0
  obtain ⟨co,eo⟩ := prepared_horner_readback platform poseidon prepared theta middle out 4#usize hp ht cm (by decide) run1
  exact ⟨co,by simpa only [em,show (24#usize).val=24 from rfl,show (4#usize).val=4 from rfl] using eo⟩

#print axioms weightedFoldPolynomial_degree
#print axioms composition_folds_readback
end I3
