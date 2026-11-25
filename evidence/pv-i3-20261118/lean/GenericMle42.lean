import RowSum42b
import I3MLEPolynomial
noncomputable section
open scoped BigOperators
namespace I3
open Polynomial PTOP.EarlyRows
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
attribute [local irreducible] mle rowBits42

theorem tensor_model42 {F : Type*} [Field F] (coord : Fin 10 → Polynomial F) (point : List F) (z : F)
    (hc : ∀ i : Fin 10, (coord i).eval z = point.getD i.val 0) (r : Fin 1024) :
    (tensorPolynomial coord r.val).eval z =
      ∏ i : Fin 10, if rowBits42 r i then point.getD i.val 0 else 1-point.getD i.val 0 := by
  unfold tensorPolynomial
  rw [Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h : r.val/2^(9-i.val)%2=0 <;> simp [rowBits42,h,Polynomial.eval_sub,hc]

theorem mlePolynomial_model42 {F : Type*} [Field F] (table : Nat → F) (v : Column F 10)
    (coord : Fin 10 → Polynomial F) (point : List F) (z : F)
    (hc : ∀ i : Fin 10, (coord i).eval z = point.getD i.val 0)
    (ht : ∀ r : Fin 1024, table r.val = v (rowBits42 r)) :
    (mlePolynomial table coord).eval z = mle v point := by
  unfold mlePolynomial
  rw [Polynomial.eval_finsetSum]
  calc
    _ = ∑ r : Fin 1024, (∏ i : Fin 10, if rowBits42 r i then point.getD i.val 0 else 1-point.getD i.val 0) * v (rowBits42 r) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Polynomial.eval_mul, Polynomial.eval_C, tensor_model42 coord point z hc r, ht r]
      exact mul_comm _ _
    _ = mle v point := sum_to_mle42 v point

#print axioms mlePolynomial_model42
end I3
