import I3AccumulateLoop
import I3Polynomial
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def qpoly (b : Array aspis_core.field.QM31 28#usize) : Polynomial QM31Exact :=
  ∑ i : Fin 28, Polynomial.monomial i.val (absQM31 b[i.val]!)

theorem qpoly_coeff_lt (b : Array aspis_core.field.QM31 28#usize)
    (j : Nat) (hj : j<28) : (qpoly b).coeff j = absQM31 b[j]! := by
  classical
  unfold qpoly
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single (⟨j,hj⟩ : Fin 28)]
  · simp only [Polynomial.coeff_monomial,↓reduceIte]
  · intro i _ hi
    have hn : i.val ≠ j := by intro he; exact hi (Fin.ext he)
    simp only [Polynomial.coeff_monomial,ite_eq_right hn]
  · simp

theorem qpoly_coeff_ge (b : Array aspis_core.field.QM31 28#usize)
    (j : Nat) (hj : 28≤j) : (qpoly b).coeff j = 0 := by
  classical
  unfold qpoly
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hn : i.val ≠ j := by omega
  simp only [Polynomial.coeff_monomial,ite_eq_right hn]

theorem accumulate_polynomial (platform : I1.PlatformWord64)
    (basis : Array aspis_core.field.M31 28#usize) (scale : aspis_core.field.QM31)
    (old out : Array aspis_core.field.QM31 28#usize)
    (hb : ∀ x ∈ basis.val, CanonM31 x) (hs : CanonQM31 scale)
    (ho : ∀ x ∈ old.val, CanonQM31 x)
    (success : host_sumcheck.accumulate_scaled old basis scale = ok out) :
    (∀ x ∈ out.val, CanonQM31 x) ∧
    qpoly out = qpoly old + C (absQM31 scale)*(mpoly basis).map baseToQ := by
  obtain ⟨hc,he⟩ := accumulate_loop_refines platform basis scale old out hb hs ho success
  refine ⟨hc,?_⟩
  apply Polynomial.ext
  intro j
  rw [Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_map]
  by_cases hj : j<28
  · rw [qpoly_coeff_lt out j hj,qpoly_coeff_lt old j hj,mpoly_coeff_lt basis j hj]
    exact he j hj
  · rw [qpoly_coeff_ge out j (by omega),qpoly_coeff_ge old j (by omega),
      mpoly_coeff_ge basis j (by omega),map_zero,mul_zero,add_zero]

theorem zero_qpoly : qpoly (Array.repeat 28#usize aspis_core.field.QM31.ZERO) = 0 := by
  apply Polynomial.ext
  intro j
  by_cases hj : j<28
  · rw [qpoly_coeff_lt _ j hj]
    simp only [Array.getElem!_Nat_eq,Array.repeat_val,show (28#usize).val=28 from rfl,
      List.getElem!_replicate,hj,↓reduceIte,absQM31_zero,Polynomial.coeff_zero]
  · rw [qpoly_coeff_ge _ j (by omega),Polynomial.coeff_zero]

#print axioms qpoly_coeff_lt
#print axioms qpoly_coeff_ge
#print axioms accumulate_polynomial
#print axioms zero_qpoly
end I3
