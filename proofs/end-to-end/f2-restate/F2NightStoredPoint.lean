import GSRuntimeInitialDistanceEncoderBridge

/-! A bounded base-field schedule for each exact stored encoder coordinate. -/
set_option autoImplicit false

namespace AspisE2E.F2Night

open AspisCircleGroupOrder AspisV7ExactOneFoldDomains AspisWideTower
open AspisWide.GSRuntimeInitialDistanceEncoderBridge (initialRuntimePoint)

/-- Count base-field products (including squares), additions or subtractions,
inversions and embeddings as separate operations. -/
structure PointWork where
  products : Nat
  additions : Nat
  inversions : Nat
  embeddings : Nat

def PointWork.plus (a b : PointWork) : PointWork :=
  ⟨a.products + b.products, a.additions + b.additions,
    a.inversions + b.inversions, a.embeddings + b.embeddings⟩

private def circleProduct (a b : C) : C × PointWork :=
  (mulC a b, ⟨4, 2, 0, 0⟩)

private def circleSquares (base : C) : Nat → C × PointWork
  | 0 => (base, ⟨0, 0, 0, 0⟩)
  | k + 1 =>
    let out := circleSquares base k
    let sq := circleProduct out.1 out.1
    (sq.1, out.2.plus sq.2)

private theorem circleSquares_spec (base : C) (k : Nat) :
    circleSquares base k = (base ^ (2 ^ k), ⟨4 * k, 2 * k, 0, 0⟩) := by
  induction k with
  | zero => simp [circleSquares]
  | succ k ih =>
    simp only [circleSquares, ih, circleProduct, PointWork.plus, Nat.add_zero]
    rw [Nat.pow_succ, pow_mul, pow_two]
    rfl

/-- Scan a fixed number of exponent bits, using one square and one product
per bit. For a zero bit the product uses the circle identity. -/
private def circleBits (base : C) : Nat → Nat → C × PointWork
  | 0, _ => (1, ⟨0, 0, 0, 0⟩)
  | k + 1, n =>
    let out := circleBits base k (n / 2)
    let sq := circleProduct out.1 out.1
    let next := circleProduct sq.1 (if n % 2 = 0 then 1 else base)
    (next.1, (out.2.plus sq.2).plus next.2)

private theorem circleBits_spec (base : C) (k n : Nat) (hn : n < 2 ^ k) :
    circleBits base k n = (base ^ n, ⟨8 * k, 4 * k, 0, 0⟩) := by
  induction k generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [h, circleBits]
  | succ k ih =>
    rw [Nat.pow_succ] at hn
    simp only [circleBits, ih (n / 2) (by omega), circleProduct, PointWork.plus, Nat.add_zero]
    have ha : 8 * k + 4 + 4 = 8 * (k + 1) := by omega
    have hb : 4 * k + 2 + 2 = 4 * (k + 1) := by omega
    rw [ha, hb]
    apply congrArg (fun z : C => (z, (⟨8 * (k + 1), 4 * (k + 1), 0, 0⟩ : PointWork)))
    change (base ^ (n / 2) * base ^ (n / 2)) * (if n % 2 = 0 then 1 else base) = _
    rw [← pow_add]
    split <;> rename_i h
    · rw [mul_one]
      exact congrArg (fun e : Nat => base ^ e) (by omega)
    · rw [← pow_succ]
      exact congrArg (fun e : Nat => base ^ e) (by omega)

/-- Construct the point from the actual fibre-major index, with a 10-square
shift of the deployed generator and a 21-bit odd exponent. -/
def meteredStoredPoint (i : Fin (2 ^ 20)) : C × PointWork :=
  let j := storedInitialNaturalIndex20 i
  let base := circleSquares g 10
  let out := circleBits base.1 21 (2 * j.val + 1)
  (out.1, base.2.plus out.2)

theorem meteredStoredPoint_spec (i : Fin (2 ^ 20)) :
    meteredStoredPoint i = (storedInitialCirclePoint20 i, ⟨208, 104, 0, 0⟩) := by
  have hj : (storedInitialNaturalIndex20 i).val < 1048576 :=
    (storedInitialNaturalIndex20 i).isLt
  have h : 2 * (storedInitialNaturalIndex20 i).val + 1 < 2 ^ 21 := by omega
  have hcast (j : Nat) : AspisV6EncoderDistance.initialCircleExponent j =
      ((2 ^ 10 * (2 * j + 1) : Nat) : Int) := by
    simp only [AspisV6EncoderDistance.initialCircleExponent, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  simp only [meteredStoredPoint, circleSquares_spec, circleBits_spec _ 21 _ h,
    storedInitialCirclePoint20_eq_zpow, hcast, zpow_natCast, pow_mul]
  rfl

/-- Construct the exact base-field stereographic quotient before embedding
it into the wide tower. -/
def meteredRuntimePoint (i : Fin 1048576) : WideExact × PointWork :=
  let out := meteredStoredPoint i
  let den := 1 + X out.1
  let quotient := out.1.1.2 * den⁻¹
  (algebraMap (ZMod P) WideExact quotient, out.2.plus ⟨1, 1, 1, 1⟩)

theorem meteredRuntimePoint_spec (i : Fin 1048576) :
    meteredRuntimePoint i = (initialRuntimePoint i, ⟨209, 105, 1, 1⟩) := by
  simp only [meteredRuntimePoint, meteredStoredPoint_spec, initialRuntimePoint, div_eq_mul_inv]
  rfl

theorem meteredRuntimePoint_den_ne_zero (i : Fin 1048576) :
    1 + X (meteredStoredPoint i).1 ≠ 0 := by
  have denom (z : C) (hz : X z ≠ -1) : 1 + X z ≠ 0 := by
    intro h
    exact hz (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h))
  rw [meteredStoredPoint_spec]
  exact denom (storedInitialCirclePoint20 i) (storedInitialCirclePoint20_x_ne_neg_one i)

#print axioms meteredStoredPoint_spec
#print axioms meteredRuntimePoint_spec
#print axioms meteredRuntimePoint_den_ne_zero

end AspisE2E.F2Night
