import AspisPinnedFirstIntegerCells
import AspisPinnedTerminalChallenges
import AspisPinnedFinalMessageFold
import AspisWeightsOptimizedMle
import AspisFinalQueryExtension
/-! Single-operation product certificates. The concrete consumer supplies
bounded remainder cells; zero, one, powers and inversion stay symbolic. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PinnedArithmetic
open AspisWideTower AspisV8R15.ExactTowerBase AspisR1

theorem product_mul {E : Type} [Ring E] (a b c : E) (h : 0+a*b=c) : a*b=c := by
  simpa only [zero_add] using h

theorem product_add {E : Type} [Ring E] (a b c : E) (h : a+1*b=c) : a+b=c := by
  simpa only [one_mul] using h

theorem product_sub {E : Type} [Ring E] (a b c : E) (h : c+b=a) : a-b=c := by
  exact sub_eq_iff_eq_add.mpr h.symm

theorem product_power {E : Type} [Monoid E] (a b c : E) (n : Nat)
    (hp : a^n=b) (hm : b*a=c) : a^(n+1)=c := by rw [pow_succ,hp,hm]

theorem product_inverse {E : Type} [Field E] (a b : E) (h : a*b=1) : a⁻¹=b :=
  inverse_of_product_one a b h

theorem product_zero_right {E : Type} [AddMonoid E] (a : E) : a+0=a := add_zero a

theorem product_zero_left {E : Type} [AddMonoid E] (a : E) : 0+a=a := zero_add a

theorem product_one_right {E : Type} [Monoid E] (a : E) : a*1=a := mul_one a

theorem product_one_left {E : Type} [Monoid E] (a : E) : 1*a=a := one_mul a

#print axioms product_mul
#print axioms product_add
#print axioms product_sub
#print axioms product_power
#print axioms product_inverse
#print axioms product_zero_right
#print axioms product_zero_left
#print axioms product_one_right
#print axioms product_one_left
end AspisRefine.PinnedArithmetic
