import I3MaskCoefficients
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

theorem writerStage_congr {F : Type*} (initial initial' values values' : Nat → F)
    (exponent : Nat → Nat) (k j : Nat) (hi : initial j=initial' j)
    (hv : ∀ i, i<k → values i=values' i) :
    writerStage initial values exponent k j=writerStage initial' values' exponent k j := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    simp only [writerStage]
    split_ifs
    · exact hv k (by omega)
    · exact ih (by intro i h; exact hv i (by omega))

theorem writerStage_eval (initial values : Nat → Polynomial QM31Exact)
    (exponent : Nat → Nat) (k j : Nat) (x : QM31Exact) :
    (writerStage initial values exponent k j).eval x=
      writerStage (fun i => (initial i).eval x) (fun i => (values i).eval x) exponent k j := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [writerStage]; split_ifs <;> first | rfl | exact ih

theorem writerStage_degree (initial values : Nat → Polynomial QM31Exact)
    (exponent : Nat → Nat) (k j d : Nat) (hi : (initial j).natDegree≤d)
    (hv : ∀ i, i<k → (values i).natDegree≤d) :
    (writerStage initial values exponent k j).natDegree≤d := by
  induction k with
  | zero => exact hi
  | succ k ih =>
    simp only [writerStage]
    split_ifs
    · exact hv k (by omega)
    · exact ih (by intro i h; exact hv i (by omega))

def maskCoefficientPolynomial (c1 mask : Nat → Polynomial QM31Exact) : Nat → Polynomial QM31Exact :=
  maskCoefficients (fun i => C (towerBasis i)) c1 mask

theorem maskCoefficientPolynomial_degree (c1 mask : Nat → Polynomial QM31Exact)
    (hc : ∀ i, i<16 → (c1 i).natDegree≤1) (hm : ∀ i, i<10 → (mask i).natDegree≤1)
    (j : Nat) : (maskCoefficientPolynomial c1 mask j).natDegree≤1 := by
  apply writerStage_degree
  · apply writerStage_degree
    · simp
    · intro i hi
      exact Polynomial.natDegree_mul_le.trans (by simpa using hc i hi)
  · intro i hi
    exact Polynomial.natDegree_mul_le.trans (by simpa using hm i hi)

#print axioms writerStage_congr
#print axioms writerStage_eval
#print axioms writerStage_degree
#print axioms maskCoefficientPolynomial_degree
end I3
