import I3SelectorsPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def rowSelectorPolynomial (high low : Nat → Polynomial QM31Exact) (row : Usize) :=
  high (Usize.wrapping_shr row 4#u32).val*low (row &&& 15#usize).val

theorem selector_row_polynomial
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) (row : Usize)
    (out : aspis_core.field.QM31)
    (ch : ∀ q ∈ selectors.high.val, CanonQM31 q) (cl : ∀ q ∈ selectors.low.val, CanonQM31 q)
    (high low : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (eh : ∀ i, (high i).eval x=absQM31 selectors.high[i]!)
    (el : ∀ i, (low i).eval x=absQM31 selectors.low[i]!)
    (success : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row selectors row=ok out) :
    CanonQM31 out ∧ absQM31 out=(rowSelectorPolynomial high low row).eval x := by
  unfold aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors.row at success
  simp only [lift,bind_ok] at success
  obtain ⟨a,ha,success⟩ := I1.bind_returns _ _ _ success
  obtain ⟨b,hb,success⟩ := I1.bind_returns _ _ _ success
  have ca := I1.array_index_preserves CanonQM31 selectors.high ch _ a ha
  have cb := I1.array_index_preserves CanonQM31 selectors.low cl _ b hb
  obtain ⟨co,eo⟩ := returned_total (qm31_mul_refines a b ca cb) success
  refine ⟨co,?_⟩
  rw [eo,I2.index_read selectors.high _ a ha,I2.index_read selectors.low _ b hb]
  simp only [rowSelectorPolynomial,Polynomial.eval_mul,eh,el]

theorem rowSelectorPolynomial_degree (high low : Nat → Polynomial QM31Exact) (row : Usize)
    (dh dl : Nat) (hh : ∀ i, (high i).natDegree≤dh) (hl : ∀ i, (low i).natDegree≤dl) :
    (rowSelectorPolynomial high low row).natDegree≤dh+dl := by
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hh _) (hl _))

#print axioms selector_row_polynomial
#print axioms rowSelectorPolynomial_degree
end I3
