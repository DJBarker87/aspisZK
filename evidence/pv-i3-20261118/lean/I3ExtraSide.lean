import I3ArraySlice
import I3NativeMLE
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
open PVSim.SourceGuard
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

def extraSidePolynomial (coefficients : Array aspis_core.field.QM31 1024#usize) (s : Nat) : Polynomial QM31Exact :=
  ∑ i : Fin 28, Polynomial.monomial i.val (absQM31 coefficients.val[s*28+i.val]!)

theorem extraSidePolynomial_degree (coefficients : Array aspis_core.field.QM31 1024#usize) (s : Nat) :
    (extraSidePolynomial coefficients s).natDegree≤27 := by
  unfold extraSidePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem extraSidePolynomial_eval (coefficients : Array aspis_core.field.QM31 1024#usize) (s : Nat) (x : QM31Exact) :
    (extraSidePolynomial coefficients s).eval x=
      ∑ i ∈ Finset.range 28, absQM31 coefficients.val[s*28+i]! * x^i := by
  unfold extraSidePolynomial
  rw [Polynomial.eval_finsetSum]
  simp_rw [Polynomial.eval_monomial]
  exact Fin.sum_univ_eq_sum_range (fun i : Nat => absQM31 coefficients.val[s*28+i]!*x^i) 28

theorem extra_side_refines (platform : I1.PlatformWord64)
    (coefficients : Array aspis_core.field.QM31 1024#usize) (s : Usize)
    (hs : s.val<2) (hc : ∀ y ∈ coefficients.val, CanonQM31 y)
    (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ out, host_semantic.extra_side coefficients s x=ok out ∧ CanonQM31 out ∧
      absQM31 out=(extraSidePolynomial coefficients s.val).eval (absQM31 x) := by
  let lo := Usize.wrapping_mul s 28#usize
  let hi := Usize.wrapping_add lo 28#usize
  have vlo : lo.val=s.val*28 := by
    simpa only [lo,show (28#usize).val=28 from rfl] using
      I2.wrap_mul_small platform s 28#usize (by simp; omega)
  have vhi : hi.val=s.val*28+28 := by
    have h := I2.wrap_add_small platform lo 28#usize (by rw [vlo]; simp; omega)
    simpa only [hi,vlo,show (28#usize).val=28 from rfl] using h
  obtain ⟨side,hindex,hside⟩ := array_slice_total coefficients lo hi (by rw [vlo,vhi]; omega)
    (by simpa only [Array.length,Array.property,show (1024#usize).val=1024 from rfl] using
      (show hi.val≤1024 by rw [vhi]; omega))
  have hlen : side.length=28 := by
    change side.val.length=28
    rw [hside,List.slice_length,coefficients.property,vlo,vhi]
    change min (1024-s.val*28) (s.val*28+28-s.val*28)=28
    omega
  have hread : ∀ i, i<28 → side.val[i]! =coefficients.val[s.val*28+i]! := by
    intro i hib
    rw [hside,slice_list_read coefficients.val lo.val hi.val i (by rw [vlo,vhi]; omega)
      (by rw [coefficients.property,vhi]; change s.val*28+28≤1024; omega)
      (by rw [vlo,vhi]; omega),vlo]
  have hcside : ∀ i, i<side.length → ValueCanonical side.val[i]! := by
    intro i hib
    rw [hread i (by omega)]
    apply list_get_preserves CanonQM31 coefficients.val hc
    rw [coefficients.property]
    change s.val*28+i<1024
    omega
  obtain ⟨out,hout,cout,pout⟩ := extra_horner_evaluation platform absQM31
    concrete_qm31_add concrete_qm31_mul side x hx hcside (by rw [hlen]; omega) absQM31_zero
  refine ⟨out,?_,cout,?_⟩
  · simpa only [host_semantic.extra_side,lift,bind_ok,lo,hi,hindex,bind_ok] using hout
  · rw [pout,hlen,extraSidePolynomial_eval]
    apply Finset.sum_congr rfl
    intro i hib
    rw [hread i (Finset.mem_range.mp hib)]

#print axioms extraSidePolynomial_degree
#print axioms extraSidePolynomial_eval
#print axioms extra_side_refines
end I3
