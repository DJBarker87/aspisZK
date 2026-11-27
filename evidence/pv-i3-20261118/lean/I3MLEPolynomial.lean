import I3NativeMLE
import Mathlib.Algebra.Polynomial.BigOperators
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open AspisV8R15.ExactTowerBase Polynomial
set_option linter.unusedSimpArgs false

variable {F : Type*} [Field F]
def coordinatePolynomial (base : Fin 10 → F) (j i : Fin 10) : Polynomial F :=
  if i=j then X else C (base i)

def tensorPolynomial (p : Fin 10 → Polynomial F) (r : Nat) : Polynomial F :=
  ∏ i : Fin 10, if r/2^(9-i.val)%2=0 then 1-p i else p i

def mlePolynomial (table : Nat → F) (p : Fin 10 → Polynomial F) : Polynomial F :=
  ∑ r : Fin 1024, C (table r.val)*tensorPolynomial p r.val

theorem tensorPolynomial_degree (p : Fin 10 → Polynomial F) (d : Fin 10 → Nat)
    (hp : ∀ i, (p i).natDegree≤d i) (r : Nat) :
    (tensorPolynomial p r).natDegree ≤ ∑ i, d i := by
  unfold tensorPolynomial
  apply (Polynomial.natDegree_prod_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  split_ifs
  · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (hp i))
  · exact hp i

theorem mlePolynomial_degree (table : Nat → F) (p : Fin 10 → Polynomial F) (d : Fin 10 → Nat)
    (hp : ∀ i, (p i).natDegree≤d i) :
    (mlePolynomial table p).natDegree ≤ ∑ i, d i := by
  unfold mlePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro r _
  exact Polynomial.natDegree_mul_le.trans (by
    simpa only [Polynomial.natDegree_C,zero_add] using tensorPolynomial_degree p d hp r.val)

theorem coordinatePolynomial_degree (base : Fin 10 → F) (j i : Fin 10) :
    (coordinatePolynomial base j i).natDegree ≤ if i=j then 1 else 0 := by
  by_cases he : i=j <;> simp [coordinatePolynomial,he]

theorem mle_line_degree (table : Nat → F) (base : Fin 10 → F) (j : Fin 10) :
    (mlePolynomial table (coordinatePolynomial base j)).natDegree ≤ 1 := by
  have h := mlePolynomial_degree table (coordinatePolynomial base j)
    (fun i => if i=j then 1 else 0) (coordinatePolynomial_degree base j)
  simpa using h

theorem native_tensor_polynomial (point : Array aspis_core.field.QM31 10#usize)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 point.val[i.val]!) (r : Nat) :
    tensorWeight point r=(tensorPolynomial p r).eval x := by
  unfold tensorWeight tensorPolynomial
  rw [←Fin.prod_univ_eq_prod_range,Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases he : r/2^(9-i.val)%2=0
  · simp only [he,↓reduceIte,Polynomial.eval_sub,Polynomial.eval_one,hp i]
  · simp only [he,↓reduceIte,hp i]

theorem multilinear_polynomial (platform : I1.PlatformWord64)
    (column : Slice aspis_core.field.QM31) (point : Array aspis_core.field.QM31 10#usize)
    (hsize : Slice.len column=1024#usize)
    (hc : ∀ i, i<column.length → CanonQM31 column.val[i]!)
    (hcan : ∀ i, i<10 → CanonQM31 point.val[i]!)
    (p : Fin 10 → Polynomial QM31Exact) (x : QM31Exact)
    (hp : ∀ i : Fin 10, (p i).eval x=absQM31 point.val[i.val]!) :
    ∃ out, aspis_statement.constraints_v4.multilinear_evaluate_qm31 column point=ok (some out) ∧
      CanonQM31 out ∧ absQM31 out=(mlePolynomial (fun r => absQM31 column.val[r]!) p).eval x := by
  obtain ⟨out,he,hco,hd⟩ := multilinear_dense platform column point hsize hc hcan
  refine ⟨out,he,hco,?_⟩
  rw [hd]
  unfold mlePolynomial
  rw [←Fin.sum_univ_eq_sum_range,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [Polynomial.eval_mul,Polynomial.eval_C,native_tensor_polynomial point p x hp r.val]

#print axioms tensorPolynomial_degree
#print axioms mlePolynomial_degree
#print axioms coordinatePolynomial_degree
#print axioms mle_line_degree
#print axioms native_tensor_polynomial
#print axioms multilinear_polynomial
end I3
