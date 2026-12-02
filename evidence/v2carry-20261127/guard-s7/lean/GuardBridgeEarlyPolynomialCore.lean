import GuardBridgeEarlySourceChart
import Mathlib.Data.ZMod.Basic

/-! Pure polynomial cores matching the arithmetic in coverage_power_cell and
coverage_round. No emitted code or native loop is identified by these lemmas. -/
noncomputable section
namespace PTOP.GuardBridgeEarlyPolynomialCore
open Polynomial PTOP.EarlyRows
variable {F : Type*} [Field F]

/-- Repeated coverage_power_step is multiplication by this linear factor. -/
def linearPower (a b : F) (e : Nat) : Polynomial F := (C a+C b*X)^e

/-- The coefficient update reads only k and k-1 of the old polynomial. -/
theorem linear_mul_coeff (p : Polynomial F) (a b : F) (k : Nat) :
    (p*(C a+C b*X)).coeff k =
      p.coeff k*a + if k=0 then 0 else p.coeff (k-1)*b := by
  cases k with
  | zero => simp [mul_add,← mul_assoc]
  | succ k => simp [mul_add,← mul_assoc]

/-- This algebraic recurrence has no array or descending-loop premise. -/
theorem linearPower_step (a b : F) (e k : Nat) :
    (linearPower a b (e+1)).coeff k =
      (linearPower a b e).coeff k*a +
        if k=0 then 0 else (linearPower a b e).coeff (k-1)*b := by
  simpa only [linearPower,pow_succ] using linear_mul_coeff ((C a+C b*X)^e) a b k

/-- Multiplication by the current Boolean MLE factor is precisely the
coverage_round direct-plus-shifted coefficient expression. -/
theorem round_coeff (p : Polynomial F) (bit : Bool) (k : Nat) :
    (if bit then p*X else p*(1-X)).coeff (k+1) =
      if bit then p.coeff k else p.coeff (k+1)-p.coeff k := by
  cases bit <;> simp [mul_sub]

/-- Exact coefficient identity, stronger than canonical_shape's evaluations.
The named added inputs are the node identification/injectivity and degree,
not source validity or a desired surjectivity conclusion. -/
theorem canonicalEncode_polynomial (nodes : Fin 28 → F)
    (AddedNodesInjective : Function.Injective nodes) (p : Polynomial F)
    (AddedDegree : p.natDegree < 28) :
    canonicalEncode nodes (fun x => p.eval x) = coeffWire p := by
  have hd : p.degree < (28 : WithBot Nat) :=
    lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast AddedDegree)
  have hi : Set.InjOn nodes (Finset.univ : Finset (Fin 28)) := AddedNodesInjective.injOn
  have hpoly : Lagrange.interpolate Finset.univ nodes (fun i => p.eval (nodes i))=p := by
    apply Eq.symm
    apply Lagrange.eq_interpolate hi
    simpa using hd
  change coeffWire (Lagrange.interpolate Finset.univ nodes (fun i => p.eval (nodes i)))=_
  rw [hpoly]

#print axioms linear_mul_coeff
#print axioms linearPower_step
#print axioms round_coeff
#print axioms canonicalEncode_polynomial
end PTOP.GuardBridgeEarlyPolynomialCore
