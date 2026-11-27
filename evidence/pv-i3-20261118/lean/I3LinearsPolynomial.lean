import I3LinearsReadback
import I3MaskHorner
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def linearFormPolynomial (a b : QM31Exact) (p : Nat → Polynomial QM31Exact) :=
  C a*linearSuffix p 0+C b*linearWeighted p 0

theorem linearSuffix_eval (p : Nat → Polynomial QM31Exact) (k : Nat) (x : QM31Exact) :
    (linearSuffix p k).eval x=linearSuffix (fun i => (p i).eval x) k := by
  simp [linearSuffix,Polynomial.eval_finsetSum]

theorem linearWeighted_eval (p : Nat → Polynomial QM31Exact) (k : Nat) (x : QM31Exact) :
    (linearWeighted p k).eval x=linearWeighted (fun i => (p i).eval x) k := by
  simp [linearWeighted,Polynomial.eval_finsetSum,linearSuffix_eval]

theorem linearSuffix_degree (p : Nat → Polynomial QM31Exact) (k : Nat)
    (hp : ∀ i, i<10 → (p i).natDegree≤1) : (linearSuffix p k).natDegree≤1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact hp i (Finset.mem_Ico.mp hi).2

theorem linearWeighted_degree (p : Nat → Polynomial QM31Exact) (k : Nat)
    (hp : ∀ i, i<10 → (p i).natDegree≤1) : (linearWeighted p k).natDegree≤1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact linearSuffix_degree p i hp

theorem linearFormPolynomial_degree (a b : QM31Exact) (p : Nat → Polynomial QM31Exact)
    (hp : ∀ i, i<10 → (p i).natDegree≤1) : (linearFormPolynomial a b p).natDegree≤1 := by
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact Polynomial.natDegree_mul_le.trans (by simpa using linearSuffix_degree p 0 hp)
  · exact Polynomial.natDegree_mul_le.trans (by simpa using linearWeighted_degree p 0 hp)

theorem selected_linears_polynomial (platform : I1.PlatformWord64)
    (point : Array aspis_core.field.QM31 10#usize) (linear explicitValue : aspis_core.field.QM31)
    (hp : ∀ y ∈ point.val, CanonQM31 y)
    (p : Nat → Polynomial QM31Exact) (x : QM31Exact)
    (he : ∀ i, i<10 → (p i).eval x=absQM31 point[i]!)
    (success : aspis_core.state_only_hiding.selected_mask_linears point=ok (linear,explicitValue)) :
    CanonQM31 linear ∧ CanonQM31 explicitValue ∧
    absQM31 linear=(linearFormPolynomial 3 22 p).eval x ∧
    absQM31 explicitValue=(linearFormPolynomial 275 150 p).eval x := by
  obtain ⟨cl,ce,el,ee⟩ := selected_linears_readback platform point linear explicitValue hp success
  have hs : linearSuffix (fun i => (p i).eval x) 0=linearSuffix (fun i => absQM31 point[i]!) 0 := by
    apply Finset.sum_congr rfl
    intro i hi
    exact he i (Finset.mem_Ico.mp hi).2
  have hw : linearWeighted (fun i => (p i).eval x) 0=linearWeighted (fun i => absQM31 point[i]!) 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact he j (Finset.mem_Ico.mp hj).2
  exact ⟨cl,ce,by simpa [linearFormPolynomial,linearSuffix_eval,linearWeighted_eval,hs,hw] using el,
    by simpa [linearFormPolynomial,linearSuffix_eval,linearWeighted_eval,hs,hw] using ee⟩

#print axioms linearFormPolynomial_degree
#print axioms selected_linears_polynomial
end I3
