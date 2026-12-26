import P5.Numbers
import Sound.Campaign
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

namespace V2.Compose

/-- Exact rational per-proof STARK soundness bound using the proved
`V2.Sound.readLimit` and `V2.Sound.submitLimit` constants (no multi-user or
cross-submission `J` collision term). -/
def perProofStarkBound (Q k : ℕ) : ℚ :=
  (Q : ℚ) * V2.Sound.readLimit + (k : ℚ) * V2.Sound.submitLimit

theorem perProofStarkBound_nonneg (Q k : ℕ) : 0 ≤ perProofStarkBound Q k := by
  unfold perProofStarkBound V2.Sound.readLimit V2.Sound.submitLimit V2.Sound.unit133
  positivity

theorem readLimit_nonneg : 0 ≤ (V2.Sound.readLimit : ℝ) := by
  unfold V2.Sound.readLimit V2.Sound.unit133
  positivity

theorem submitLimit_nonneg : 0 ≤ (V2.Sound.submitLimit : ℝ) := by
  unfold V2.Sound.submitLimit V2.Sound.unit133
  positivity

/-- Exact real comparison `readLimit < 2^(-133.6)` from `V2.Sound.fractional_limits`. -/
theorem readLimit_lt_pow133_6 :
    (V2.Sound.readLimit : ℝ) < (2 : ℝ) ^ (-(668 : ℝ) / 5) := by
  have h5q : V2.Sound.readLimit ^ 5 < 1 / (2 : ℚ) ^ 668 :=
    V2.Sound.fractional_limits.1
  have h5r : (V2.Sound.readLimit : ℝ) ^ 5 < 1 / (2 : ℝ) ^ 668 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr h5q
  have hpow : ((2 : ℝ) ^ (-(668 : ℝ) / 5)) ^ 5 = 1 / (2 : ℝ) ^ 668 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(668 : ℝ) / 5)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [← hpow] at h5r
  have hnn : 0 ≤ (2 : ℝ) ^ (-(668 : ℝ) / 5) := by positivity
  by_contra h
  push Not at h
  exact (not_le_of_gt h5r) (pow_le_pow_left₀ hnn h 5)

/-- Exact real comparison `submitLimit < 2^(-133.5)` from `V2.Sound.fractional_limits`. -/
theorem submitLimit_lt_pow133_5 :
    (V2.Sound.submitLimit : ℝ) < (2 : ℝ) ^ (-(267 : ℝ) / 2) := by
  have h2q : V2.Sound.submitLimit ^ 2 < 1 / (2 : ℚ) ^ 267 :=
    V2.Sound.fractional_limits.2
  have h2r : (V2.Sound.submitLimit : ℝ) ^ 2 < 1 / (2 : ℝ) ^ 267 := by
    simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (Rat.cast_lt (K := ℝ)).mpr h2q
  have hpow : ((2 : ℝ) ^ (-(267 : ℝ) / 2)) ^ 2 = 1 / (2 : ℝ) ^ 267 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(267 : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [← hpow] at h2r
  have hnn : 0 ≤ (2 : ℝ) ^ (-(267 : ℝ) / 2) := by positivity
  by_contra h
  push Not at h
  exact (not_le_of_gt h2r) (pow_le_pow_left₀ hnn h 2)

/-- Per-proof bound matches the `Q · 2^(-133.6) + k · 2^(-133.5)` headline expression. -/
theorem perProofStarkBound_le_pow (Q k : ℕ) :
    (perProofStarkBound Q k : ℝ) ≤
      (Q : ℝ) * (2 : ℝ) ^ (-(668 : ℝ) / 5) + (k : ℝ) * (2 : ℝ) ^ (-(267 : ℝ) / 2) := by
  unfold perProofStarkBound
  push_cast
  exact add_le_add
    (mul_le_mul_of_nonneg_left readLimit_lt_pow133_6.le (Nat.cast_nonneg Q))
    (mul_le_mul_of_nonneg_left submitLimit_lt_pow133_5.le (Nat.cast_nonneg k))

theorem perProofStarkBound_lt_pow (Q k : ℕ) (h : 0 < Q ∨ 0 < k) :
    (perProofStarkBound Q k : ℝ) <
      (Q : ℝ) * (2 : ℝ) ^ (-(668 : ℝ) / 5) + (k : ℝ) * (2 : ℝ) ^ (-(267 : ℝ) / 2) := by
  unfold perProofStarkBound
  push_cast
  rcases h with hQ | hk
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left readLimit_lt_pow133_6 (Nat.cast_pos.mpr hQ))
      (mul_le_mul_of_nonneg_left submitLimit_lt_pow133_5.le (Nat.cast_nonneg k))
  · exact add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left readLimit_lt_pow133_6.le (Nat.cast_nonneg Q))
      (mul_lt_mul_of_pos_left submitLimit_lt_pow133_5 (Nat.cast_pos.mpr hk))

/-- Single submission (`Q = 0, k = 1`) has error strictly below `2^-133` and `2^-133.5`. -/
theorem perProofStark_single_lt :
    perProofStarkBound 0 1 < V2.Sound.unit133 ∧
    (V2.Sound.R : ℝ) < (2 : ℝ) ^ (-(267 : ℝ) / 2) := by
  constructor
  · unfold perProofStarkBound V2.Sound.submitLimit
    have hPos : 0 < V2.Sound.unit133 := V2.Sound.unit_pos
    simp only [Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
    linarith
  · have hR : (V2.Sound.R : ℝ) ≤ (V2.Sound.submitLimit : ℝ) := by
      exact_mod_cast V2.Sound.submission_bound
    exact hR.trans_lt submitLimit_lt_pow133_5

/-- The byte sampler inflates the field bound by less than 2⁻⁹⁵ in relative terms.
Round outward before comparing fifth powers. -/
theorem byteRead_lt :
    ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) < (2 : ℝ) ^ (-(668 : ℝ) / 5) := by
  have hi : V2.Sound.RO.factor ≤ 6591 / 6590 := by
    have h := V2.Sound.RO.factor_small
    linarith only [h]
  have upper := mul_le_mul_of_nonneg_right hi
    (show (0 : ℚ) ≤ V2.Sound.readLimit from by
      unfold V2.Sound.readLimit V2.Sound.unit133
      positivity)
  have bound : (6591 / 6590 * V2.Sound.readLimit : ℚ) ^ 5 < 1 / 2^668 := by
    rw [V2.Sound.readLimit, ← mul_assoc, mul_pow, V2.Sound.unit133,
      show 668 = 3 + 133*5 by decide, pow_add, pow_mul, ← one_div_mul_one_div, one_div_pow]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  refine lt_of_le_of_lt ((Rat.cast_le (K := ℝ)).mpr upper) ?_
  have h5r := (Rat.cast_lt (K := ℝ)).mpr bound
  rw [Rat.cast_pow,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat] at h5r
  have hpow : ((2 : ℝ) ^ (-(668 : ℝ) / 5)) ^ 5 = 1 / (2 : ℝ) ^ 668 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(668 : ℝ) / 5)) 5,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [← hpow] at h5r
  exact lt_of_not_ge fun h => h5r.not_ge (pow_le_pow_left₀ (by positivity) h 5)

def starkTerm (Q k : ℕ) : ℝ :=
  (Q : ℝ) * (2 : ℝ) ^ (-(668 : ℝ) / 5) + (k : ℝ) * (2 : ℝ) ^ (-(267 : ℝ) / 2)

/-- SHA-256 collisions and advance references in a single log. -/
def shaTerm (Q : ℕ) : ℝ := (((Q.choose 2 : ℚ) + Q * ((Q : ℚ) + 1)) / 2^256 : ℚ)

theorem rounded (Q k : ℕ) :
    ((Q * (V2.Sound.RO.factor * V2.Sound.readLimit) + V2.Sound.J Q : ℚ) : ℝ) ≤
      starkTerm Q k + shaTerm Q := by
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  exact add_le_add (le_trans (mul_le_mul_of_nonneg_left byteRead_lt.le (Nat.cast_nonneg Q))
    (le_add_of_nonneg_right (by positivity))) le_rfl

#print axioms byteRead_lt
#print axioms rounded
#print axioms perProofStarkBound_lt_pow
end V2.Compose
