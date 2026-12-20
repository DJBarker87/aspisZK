import F2KeyedWitness

/-! The numeric allowance already present in F2, with the charged
collision term and a separately bounded sum of discrepancies. -/
set_option autoImplicit false
noncomputable section
namespace AspisE2E.F2Morning

open AspisE2E.WitnessHardnessN1
open AspisE2E.UtxoConservation (epsP2Coll)
open AspisE2E.MerkleForest (poseidon2DigestCard poseidon2BirthdayBound)

def headlineWitnessAllowance (N : Nat) : ℚ :=
  (((N : ℚ) + 1) / 2 ^ 115 + 3 * (N : ℚ) / 2 ^ 34) / 2 ^ 100

def headlineErrorReserve (N : Nat) : ℚ :=
  (N : ℚ) / 2 ^ 135 + ((N : ℚ) + 1) / 2 ^ 217

theorem constant_reserve_le (N : Nat) : (1 : ℚ) / 2 ^ 217 ≤ headlineErrorReserve N := by
  unfold headlineErrorReserve
  have h := Nat.cast_nonneg (α := ℚ) N
  linarith

theorem headlineWitness_charge_with_reserve (NU QP e NH : Nat)
    (hNU : NU ≤ 2 ^ 32) (hQP : QP ≤ 2 ^ 112) (he : e ≤ 2 ^ 20) (hNH : NH ≤ 2 ^ 112) :
    let N := QP + 8000 * e + NH
    epsB4 NU N + (8/3 : ℚ) * epsP2Coll N + 1/2^219 + headlineErrorReserve N ≤
      headlineWitnessAllowance N := by
  intro N
  have hq : (N : ℚ) ≤ 2^113 + 2^33 := by
    exact_mod_cast (show N ≤ 2^113 + 2^33 by dsimp [N]; omega)
  have hu : (NU : ℚ) ≤ 2^32 := by exact_mod_cast hNU
  have a := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℚ) ≤ (N : ℚ) + 1)
  have b := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg (α := ℚ) N)
  unfold epsB4 epsKeyRec epsP2Coll poseidon2BirthdayBound p8 poseidon2DigestCard
    headlineWitnessAllowance headlineErrorReserve
  norm_num
  linarith only [a, b, Nat.cast_nonneg (α := ℚ) N]

#print axioms headlineWitness_charge_with_reserve
#print axioms constant_reserve_le
end AspisE2E.F2Morning
