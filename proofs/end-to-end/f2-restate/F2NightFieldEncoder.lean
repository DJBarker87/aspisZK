import F2NightFieldEval
import F2NightEncoderEval

/-! Include the normalizing factor in the metered WideExact symbol evaluation. -/
set_option autoImplicit false
namespace AspisE2E.F2Night

open CompPoly AspisWideTower AspisPool.AlgorithmicCircleDecoderV7
open AspisWide.InitialForwardEncoderBaseV9
open AspisWide.GSRuntimeInitialDistanceEncoderBridge

private theorem indexedPowerLoop_powerOfTwo_cost {S : Type} [Monoid S]
    (acc base : S) (k : Nat) : (indexedPowerLoop acc base (2 ^ k)).2 = k + 2 := by
  induction k generalizing base with
  | zero =>
    change (indexedPowerLoop acc base 1).2 = 2
    rw [indexedPowerLoop]
    change (indexedPowerLoop (acc * base) (base * base) 0).2 + 2 = 2
    rw [indexedPowerLoop_zero]
  | succ k ih =>
    rw [Nat.pow_succ, indexedPowerLoop]
    have hn : 2 ^ k * 2 ≠ 0 := Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by decide)
    simp only [hn, ite_false, Nat.mul_mod_left, ite_true, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    rw [ih]

/-- Costs of arithmetic on the supplied coordinate and numerator. The final
inversion is a separate WideExact operation. -/
def fieldEncoderAt (x : WideExact) (p : CPolynomial.Raw WideExact) :
    WideExact × (Nat × Nat) :=
  let sq := indexedPowerLoop 1 x 2
  let power := indexedPowerLoop 1 (1 + sq.1) 512
  let ev := fieldEval x p
  (power.1⁻¹ * ev.1, ev.2.1 + sq.2 + power.2 + 1, ev.2.2 + 1)

theorem fieldEncoderAt_value (x : WideExact) (p : CPolynomial.Raw WideExact) :
    (fieldEncoderAt x p).1 =
      ((1 + x ^ 2) ^ 512)⁻¹ * p.eval₂ (RingHom.id WideExact) x := by
  simp only [fieldEncoderAt, indexedPowerLoop_value, one_mul, fieldEval_value]

theorem fieldEncoderAt_counts (x : WideExact) (p : CPolynomial.Raw WideExact) :
    (fieldEncoderAt x p).2 = ((fieldEval x p).2.1 + 15, p.size + 1) := by
  have hs := indexedPowerLoop_powerOfTwo_cost (1 : WideExact) x 1
  have hp := indexedPowerLoop_powerOfTwo_cost (1 : WideExact)
    (1 + (indexedPowerLoop 1 x 2).1) 9
  change (indexedPowerLoop 1 x 2).2 = 3 at hs
  change (indexedPowerLoop 1 (1 + (indexedPowerLoop 1 x 2).1) 512).2 = 11 at hp
  simp only [fieldEncoderAt, hs, hp, fieldEval_additions]

def fieldInitialEncoder (m : InitialMessage WideExact) (i : Fin 1048576) :
    WideExact × (Nat × Nat) :=
  fieldEncoderAt (initialRuntimePoint i) (encodeInitialC m).val

theorem fieldInitialEncoder_value (m : InitialMessage WideExact) (i : Fin 1048576) :
    (fieldInitialEncoder m i).1 = initialRuntimeEncoder m i := by
  simp only [fieldInitialEncoder, fieldEncoderAt_value, initialRuntimeEncoder,
    CPolynomial.eval, CPolynomial.Raw.eval₂, RingHom.id_apply]

theorem fieldInitialEncoder_counts_le (m : InitialMessage WideExact) (i : Fin 1048576) :
    let costs := (fieldInitialEncoder m i).2
    costs.1 ≤ 21540 ∧ costs.2 ≤ 1026 := by
  simp only [fieldInitialEncoder, fieldEncoderAt_counts]
  have hn := initialCoefficientSize_le m
  have hm := fieldEval_products (initialRuntimePoint i) _ hn
  constructor <;> omega

#print axioms indexedPowerLoop_powerOfTwo_cost
#print axioms fieldEncoderAt_value
#print axioms fieldEncoderAt_counts
#print axioms fieldInitialEncoder_value
#print axioms fieldInitialEncoder_counts_le

end AspisE2E.F2Night
