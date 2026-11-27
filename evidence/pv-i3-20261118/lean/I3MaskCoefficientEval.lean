import I3WriterPolynomial
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

theorem maskCoefficientPolynomial_eval (c1 mask : Nat → Polynomial QM31Exact)
    (v w : Nat → QM31Exact) (x : QM31Exact)
    (hc : ∀ i, i<16 → (c1 i).eval x=v i) (hm : ∀ i, i<10 → (mask i).eval x=w i)
    (j : Nat) : (maskCoefficientPolynomial c1 mask j).eval x=maskCoefficients towerBasis v w j := by
  unfold maskCoefficientPolynomial maskCoefficients
  rw [writerStage_eval]
  apply writerStage_congr
  · rw [writerStage_eval]
    apply writerStage_congr
    · exact Polynomial.eval_zero
    · intro i hi
      simp only [Polynomial.eval_mul,Polynomial.eval_C,hc i hi]
  · intro i hi
    simp only [Polynomial.eval_mul,Polynomial.eval_C,hm i hi]

theorem native_mask_coefficient_polynomial
    (c1 : Array aspis_core.field.QM31 16#usize) (mask : Array aspis_core.field.QM31 10#usize)
    (b1 b2 : Array aspis_core.field.QM31 27#usize)
    (hc : ∀ y ∈ c1.val, CanonQM31 y) (hm : ∀ y ∈ mask.val, CanonQM31 y)
    (pc pm : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (ec : ∀ i, i<16 → (pc i).eval x=absQM31 c1[i]!)
    (em : ∀ i, i<10 → (pm i).eval x=absQM31 mask[i]!)
    (h1 : aspis_core.state_only_hiding.state_only_selected_mask_value_loop0
      {start:=0#usize,«end»:=16#usize} c1 (Array.repeat 27#usize aspis_core.field.QM31.ZERO)=ok b1)
    (h2 : aspis_core.state_only_hiding.state_only_selected_mask_value_loop1
      {start:=0#usize,«end»:=10#usize} mask b1=ok b2) :
    (∀ y ∈ b2.val, CanonQM31 y) ∧ ∀ j, j<27 →
      absQM31 b2[j]! =(maskCoefficientPolynomial pc pm j).eval x := by
  obtain ⟨cb,eb⟩ := native_mask_coefficients c1 mask b1 b2 hc hm h1 h2
  refine ⟨cb,?_⟩
  intro j hj
  rw [eb j hj,maskCoefficientPolynomial_eval pc pm _ _ x ec em j]

#print axioms maskCoefficientPolynomial_eval
#print axioms native_mask_coefficient_polynomial
end I3
