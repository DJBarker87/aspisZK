import GuardBridgeEarlyPolynomialCore
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Field.ZMod

/-! Symbolic binomial coefficient formula joining the authored semantic cell
formula to the already checked polynomial source. No exponent is unfolded. -/
noncomputable section
namespace PTOP.GuardModel
open Polynomial PTOP.GuardBridgeEarlyPolynomialCore
variable {F : Type*} [Field F]

def powerCoefficient (a b : F) (e k : Nat) : F :=
  if k ≤ e then (e.choose k : F) * a^(e-k) * b^k else 0

theorem linearPower_coeff (a b : F) (e k : Nat) :
    (linearPower a b e).coeff k = powerCoefficient a b e k := by
  have hp : linearPower a b e = ((X+C a)^e).comp (C b*X) := by
    simp [linearPower,pow_comp,add_comm]
  rw [hp,comp_C_mul_X_coeff,coeff_X_add_C_pow]
  unfold powerCoefficient
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : e<k)]
    simp

theorem linearPower_add_constant_coeff (a b constant : F) (e k : Nat) :
    (linearPower a b e+C constant).coeff k =
      powerCoefficient a b e k + if k=0 then constant else 0 := by
  rw [Polynomial.coeff_add,linearPower_coeff]
  simp [Polynomial.coeff_C]

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem smallest_linearPower_coeff (a b : ZMod 3) :
    (linearPower a b 2).coeff 1 = 2*a*b := by
  simpa [powerCoefficient] using (linearPower_coeff a b 2 1)

#print axioms linearPower_coeff
#print axioms linearPower_add_constant_coeff
#print axioms smallest_linearPower_coeff
end PTOP.GuardModel
