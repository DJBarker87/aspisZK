import I3EqualityLoop
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def equalityPolynomial (left : Fin 10 → QM31Exact) (p : Fin 10 → Polynomial QM31Exact) : Polynomial QM31Exact :=
  ∏ i : Fin 10, equalityCell (C (left i)) (p i)

theorem equalityPolynomial_degree (left : Fin 10 → QM31Exact) (p : Fin 10 → Polynomial QM31Exact)
    (d : Fin 10 → Nat) (hp : ∀ i, (p i).natDegree≤d i) :
    (equalityPolynomial left p).natDegree≤∑ i, d i := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (equalityCell_polynomial_degree (left i) (p i)).trans (hp i)

theorem equality_value_readback (platform : I1.PlatformWord64)
    (left right : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31)
    (hl : ∀ y ∈ left.val, CanonQM31 y) (hr : ∀ y ∈ right.val, CanonQM31 y)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value left right=ok out) :
    CanonQM31 out ∧ absQM31 out=equalityPrefix left right 10 := by
  unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value at success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨initial,hinit,success⟩ := I1.bind_returns _ _ _ success
  have ca := I1.array_index_preserves CanonQM31 left hl 0#usize a ha
  have cb := I1.array_index_preserves CanonQM31 right hr 0#usize b hb
  obtain ⟨ci,ei⟩ := returned_total (equality_cell_refines a b ca cb) hinit
  apply equality_loop_readback platform left right initial out hl hr ci ?_ success
  rw [ei,I2.index_read left 0#usize a ha,I2.index_read right 0#usize b hb]
  simp [equalityPrefix]

theorem equality_value_polynomial (platform : I1.PlatformWord64)
    (left right : Array aspis_core.field.QM31 10#usize) (out : aspis_core.field.QM31)
    (hl : ∀ y ∈ left.val, CanonQM31 y) (hr : ∀ y ∈ right.val, CanonQM31 y)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 right[i.val]!)
    (success : aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value left right=ok out) :
    CanonQM31 out ∧ absQM31 out=(equalityPolynomial (fun i => absQM31 left[i.val]!) p).eval x := by
  obtain ⟨co,eo⟩ := equality_value_readback platform left right out hl hr success
  refine ⟨co,?_⟩
  rw [eo]
  unfold equalityPrefix equalityPolynomial
  rw [←Fin.prod_univ_eq_prod_range,Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [equalityCell,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,
    Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_C,hp i]

#print axioms equalityPolynomial_degree
#print axioms equality_value_readback
#print axioms equality_value_polynomial
end I3
