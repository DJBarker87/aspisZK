import AspisSemanticSumcheckBoundary
import AspisSemanticArrayValues
import R1SemanticCoefficientCodec
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase
open scoped BigOperators

/-- Symbolic monomial sum equals descending Horner evaluation. -/
theorem sum_monomials_horner {K : Type} [CommSemiring K]
    (n : Nat) (f : Fin n → K) (x : K) :
    (∑ j : Fin n, f j*x^j.val) = (List.ofFn f).foldr (fun c acc => acc*x+c) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ,List.ofFn_succ,List.foldr_cons]
    simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,ih]
    exact add_comm _ _

noncomputable def semanticPolynomial (a : Array aspis_core.field.QM31 28#usize) :
    Polynomial QM31Exact :=
  ∑ j : Fin 28, Polynomial.C (absQM31 (arrayAt a j)) * Polynomial.X^j.val

theorem semanticPolynomial_eval (a : Array aspis_core.field.QM31 28#usize) (x : QM31Exact) :
    (semanticPolynomial a).eval x = a.val.foldr (fun c acc => acc*x+absQM31 c) 0 := by
  simp only [semanticPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
  rw [sum_monomials_horner]
  have ea := array_value_list a
  change List.ofFn (fun j : Fin 28 => absQM31 (arrayAt a j)) = a.val.map absQM31 at ea
  rw [ea]
  simp only [List.foldr_map]

/-- Source boundary at precisely the two model evaluation points. -/
theorem semantic_boundary_polynomial (a : Array aspis_core.field.QM31 28#usize) :
    ∃ z, aspis_r1_cost_probe.r1_semantic.semantic_boundary a = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (semanticPolynomial a).eval 0 + (semanticPolynomial a).eval 1 := by
  obtain ⟨z,hz,cz,ez⟩ := semantic_boundary_refines a
  refine ⟨z,hz,cz,?_⟩
  rw [ez,semanticPolynomial_eval,semanticPolynomial_eval]
  have hl : a.val ≠ [] := by have := a.property; intro h; rw [h] at this; scalar_tac
  cases he : a.val with
  | nil => exact False.elim (hl he)
  | cons c cs =>
    have hc : arrayAt a ⟨0,by scalar_tac⟩=c := by simp [arrayAt,he]
    simp only [he,List.foldr_cons,mul_zero,zero_add,mul_one,List.map_cons,List.sum_cons,hc]
    have hs : cs.foldr (fun c acc => acc+absQM31 c) 0=(cs.map absQM31).sum := by
      clear he
      induction cs with
      | nil => rfl
      | cons c cs ih => simp only [List.foldr_cons,List.map_cons,List.sum_cons]; rw [ih]; exact add_comm _ _
    rw [hs,add_comm ((cs.map absQM31).sum) (absQM31 c)]

/-- Source Horner evaluation equals the coefficient polynomial. -/
theorem semantic_value_polynomial
    (a : Array aspis_core.field.QM31 28#usize)
    (alpha : Array aspis_core.field.QM31 10#usize) (round : Usize)
    (hr : round.val < 10) (ha : ∀ j, CanonQM31 (arrayAt a j))
    (ht : CanonQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) :
    ∃ z, aspis_r1_cost_probe.r1_semantic.semantic_value a alpha round = .ok z ∧ CanonQM31 z ∧
      absQM31 z = (semanticPolynomial a).eval (absQM31 (arrayAt alpha ⟨round.val,by scalar_tac⟩)) := by
  obtain ⟨z,hz,cz,ez⟩ := semantic_value_refines a alpha round hr ha ht
  exact ⟨z,hz,cz,by rw [semanticPolynomial_eval]; exact ez⟩

/-- Transport to the unchanged strict coefficient codec's wide polynomial. -/
theorem semanticPolynomial_map
    (a : Array aspis_core.field.QM31 28#usize)
    (xs : AspisR1.SemanticCoefficientCodec.Coefficients)
    (hx : ∀ j, algebraMap QM31Exact AspisWideTower.WideExact (absQM31 (arrayAt a j))=(xs j).val) :
    (semanticPolynomial a).map (algebraMap QM31Exact AspisWideTower.WideExact) =
      AspisR1.SemanticCoefficientCodec.polynomial xs := by
  simp only [semanticPolynomial,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,hx,AspisR1.SemanticCoefficientCodec.polynomial]

#print axioms sum_monomials_horner
#print axioms semanticPolynomial_eval
#print axioms semantic_boundary_polynomial
#print axioms semantic_value_polynomial
#print axioms semanticPolynomial_map
end AspisRefine.Semantic
