import Bound
noncomputable section
namespace V2.Redirect2
open V2.Campaign V2.Cost2.Security V2.SimSound V2.ZK
open V2.ZK.Campaign.Seeded.Online.Wire.Joint
open scoped Classical
set_option autoImplicit false
set_option exponentiation.threshold 512

local notation "T64" => work (2^20) (2^64) (2^40) (3840*2^64)
local notation "T" => work (2^20) (2^96) (2^20) (3840*2^96)
local notation "T96" => work (2^20) (2^96) (2^40) (3840*2^96)
local notation "T128" => work (2^20) (2^128) (2^40) (3840*2^128)

/-- Lower grid point (Q = 2^64, k = 2^40, which dominates k = 1 and k = 2^20). -/
theorem games64_k40 :
    ownerBound T64 (2^20) (2^20) < (1 : ℚ)/2^210 ∧ crBound T64 < (1 : ℚ)/2^154 := by
  have dom : (T64 : ℚ) < pM^10 := by norm_num [work, pM]
  constructor
  · rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]
  · rw [crBound, ite_eq_left dom, Nat.choose_two_right]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]

/-- Middle grid point (Q = 2^96, k = 2^20). Reduce the binomial coefficient
algebraically before evaluating any numerals. -/
theorem games96 :
    ownerBound T (2^20) (2^20) < (1 : ℚ)/2^179 ∧ crBound T < (1 : ℚ)/2^91 := by
  have dom : (T : ℚ) < pM^10 := by norm_num [work, pM]
  constructor
  · rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]
  · rw [crBound, ite_eq_left dom, Nat.choose_two_right]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]

/-- Middle grid point at the largest submission budget (Q = 2^96, k = 2^40). -/
theorem games96_k40 :
    ownerBound T96 (2^20) (2^20) < (1 : ℚ)/2^179 ∧ crBound T96 < (1 : ℚ)/2^91 := by
  have dom : (T96 : ℚ) < pM^10 := by norm_num [work, pM]
  constructor
  · rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]
  · rw [crBound, ite_eq_left dom, Nat.choose_two_right]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]

/-- Upper grid point (Q = 2^128, k = 2^40): Poseidon2 games remain small even where
the SHA-256 birthday term in overhead exceeds 1. -/
theorem games128_k40 :
    ownerBound T128 (2^20) (2^20) < (1 : ℚ)/2^147 ∧ crBound T128 < (1 : ℚ)/2^27 := by
  have dom : (T128 : ℚ) < pM^10 := by norm_num [work, pM]
  constructor
  · rw [ownerBound, ite_eq_left ⟨by norm_num [work], dom⟩]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]
  · rw [crBound, ite_eq_left dom, Nat.choose_two_right]
    apply lt_of_le_of_lt (min_le_right _ _)
    norm_num [work, pM]

private theorem overhead96_lt :
    overhead (2^20) (2^96) < (6591 / 10000 : ℝ) * dy 37 := by
  apply lt_of_le_of_lt _ p0_simSoundBound_lt.1
  refine le_trans ?_ (simSoundBound_mono le_rfl (by unfold p0R; omega : 2^96 ≤ p0R)
    le_rfl (Nat.zero_le _) le_rfl)
  unfold overhead oracleCost simSoundBound
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

theorem total96 :
    total (2^20) (2^96) (2^20) (3840*2^96) (2^20) (2^20) < dy 37 := by
  have b : openingBound T (2^20) (2^20) < dy 179 + dy 91 := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    have h := add_lt_add ((Rat.cast_lt (K := ℝ)).mpr games96.1)
      ((Rat.cast_lt (K := ℝ)).mpr games96.2)
    simpa only [dy, Rat.cast_inv, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div] using h
  exact lt_trans (add_lt_add overhead96_lt b) (by norm_num [dy])

theorem total96_k40 :
    total (2^20) (2^96) (2^40) (3840*2^96) (2^20) (2^20) < dy 37 := by
  have b : openingBound T96 (2^20) (2^20) < dy 179 + dy 91 := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    have h := add_lt_add ((Rat.cast_lt (K := ℝ)).mpr games96_k40.1)
      ((Rat.cast_lt (K := ℝ)).mpr games96_k40.2)
    simpa only [dy, Rat.cast_inv, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, one_div] using h
  exact lt_trans (add_lt_add overhead96_lt b) (by norm_num [dy])

#print axioms games64_k40
#print axioms games96
#print axioms games96_k40
#print axioms games128_k40
#print axioms total96
#print axioms total96_k40
end V2.Redirect2
