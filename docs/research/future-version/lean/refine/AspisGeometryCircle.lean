import AspisGeometryValue
import AspisFormal.V7ExactOneFoldDomains

namespace AspisRefine
open AspisCircleGroupOrder
open AspisV8R15.ExactTowerBase

/-- Coordinate map to the existing CM31 model, with the original circle law. -/
def circleCM (p : C) : CM31Exact := ⟨p.1.1, p.1.2⟩

theorem circleCM_mul (p q : C) : circleCM (p*q) = circleCM p * circleCM q := by
  ext <;> simp [circleCM, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
    mul_re, mul_im, sub_eq_add_neg]

theorem circleCM_one : circleCM (1 : C) = 1 := by
  ext <;> rfl

/-- Symbolic certificate step: only one CM31 multiplication is checked for
any exponent. This prevents reduction of the exponentiation graph. -/
theorem circleCM_add_certificate (a b : Int) (x y z : CM31Exact)
    (ha : circleCM (g ^ a) = x) (hb : circleCM (g ^ b) = y)
    (hm : x * y = z) : circleCM (g ^ (a+b)) = z := by
  rw [zpow_add, circleCM_mul, ha, hb, hm]

/-- Base of the small square-and-multiply certificate DAG. -/
theorem circleCM_generator : circleCM g = (⟨2,1268011823⟩ : CM31Exact) := rfl

#print axioms circleCM_mul
#print axioms circleCM_one
#print axioms circleCM_add_certificate
#print axioms circleCM_generator
end AspisRefine
