import I3RoundPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def equalityCell {F : Type*} [CommRing F] (a b : F) : F := 1-a-b+2*(a*b)

theorem equality_cell_refines (a b : aspis_core.field.QM31) (ha : CanonQM31 a) (hb : CanonQM31 b) :
    ∃ out, aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call
      () (a,b)=ok out ∧ CanonQM31 out ∧ absQM31 out=equalityCell (absQM31 a) (absQM31 b) := by
  obtain ⟨ab,hab,cab,eab⟩ := qm31_mul_refines a b ha hb
  obtain ⟨q,hq,cq,eq⟩ := qm31_sub_refines _ a qm31_one_canon ha
  obtain ⟨q1,hq1,cq1,eq1⟩ := qm31_sub_refines q b cq hb
  obtain ⟨q2,hq2,cq2,eq2⟩ := qm31_add_refines q1 ab cq1 cab
  obtain ⟨out,ho,co,eo⟩ := qm31_add_refines q2 ab cq2 cab
  refine ⟨out,?_,co,?_⟩
  · unfold aspis_statement.pool_v1.pair_forest_semantic_terminal.equality_value.closure.Insts.CoreOpsFunctionFnPairQM31QM31QM31.call
    simp only [uncurry_apply_pair,hab,hq,hq1,hq2,ho,bind_ok]
  · rw [eo,eq2,eq1,eq,eab,absQM31_one]
    unfold equalityCell
    ring

theorem equalityCell_polynomial_degree (a : QM31Exact) (p : Polynomial QM31Exact) :
    (equalityCell (C a) p).natDegree≤p.natDegree := by
  unfold equalityCell
  have hmul : ((2 : Polynomial QM31Exact)*(C a*p)).natDegree≤p.natDegree := by
    apply Polynomial.natDegree_mul_le.trans
    have h := Polynomial.natDegree_mul_le (p:=C a) (q:=p)
    simp only [Polynomial.natDegree_ofNat,Polynomial.natDegree_C,zero_add] at h ⊢
    exact h
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le _ hmul
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le _ (Nat.le_refl _)
  simp

#print axioms equality_cell_refines
#print axioms equalityCell_polynomial_degree
end I3
