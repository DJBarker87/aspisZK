import model4.Direct

noncomputable section
namespace V2Model.Work
open V2.Sound V2.Sound.RO V2.Campaign V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 512

private theorem privacyNonneg (n Q : ℕ) : 0 ≤ pin3PrivacyBound n Q 0 0 := by
  rw [Live.pin3PrivacyBound_eq]
  refine le_trans ?_ (campaignBound_mono (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl)
  simp [campaignBound, badBound]

private theorem readBounds :
    (659/1000 : ℝ) / 2^133 ≤ ((factor * readLimit : ℚ) : ℝ) ∧
    ((factor * readLimit : ℚ) : ℝ) < (6590001/10000000 : ℝ) / 2^133 := by
  have one : (1 : ℚ) ≤ factor := le_max_of_le_left (le_max_left _ _)
  have up : factor < 1 + 1 / (2:ℚ)^95 := by linarith only [factor_small]
  have pos : 0 < readLimit := by unfold readLimit unit133; positivity
  have lo := mul_le_mul_of_nonneg_right one pos.le
  have hi := mul_lt_mul_of_pos_right up pos
  have pair : (659/1000 : ℚ) / 2^133 ≤ factor * readLimit ∧
      factor * readLimit < (6590001/10000000 : ℚ) / 2^133 :=
    ⟨le_trans (by norm_num [readLimit,unit133]) lo, hi.trans_le (by norm_num [readLimit,unit133])⟩
  constructor
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr pair.1
  · simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr pair.2

local notation "N₀" => (2^20 : ℕ)
local notation "Q₀" => (2^96 : ℕ)
local notation "S₀" => (Q₀ + 1124*N₀)

theorem error96 : (1 : ℝ) / 2^38 < error N₀ Q₀ ∧ error N₀ Q₀ < (1 : ℝ) / 2^37 := by
  have priv : pin3PrivacyBound N₀ Q₀ 0 0 < dy 130 := by
    rw [Live.pin3PrivacyBound_eq]
    exact (campaignBound_mono le_rfl le_rfl (Nat.zero_le _) (Nat.zero_le _)).trans_lt
      owner_campaignBound_bits.2
  have low := mul_le_mul_of_nonneg_left readBounds.1 (Nat.cast_nonneg (α := ℝ) S₀)
  have high := mul_lt_mul_of_pos_left readBounds.2 (show (0 : ℝ) < ((S₀ : ℕ) : ℝ) by positivity)
  unfold error algebra
  constructor
  · refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (privacyNonneg _ _) le_rfl)
      (add_le_add low le_rfl))
    norm_num [birthday, marked, coupling, Nat.choose_two_right, radix]
  · refine lt_trans (add_lt_add (add_lt_add_left priv _) (add_lt_add_left high _)) ?_
    norm_num [dy,birthday,marked,coupling,Nat.choose_two_right,radix]

theorem normalised96 :
    min 1 (error N₀ Q₀) / (Q₀ : ℝ) < (1 : ℝ) / 2^133 ∧
    (1 : ℝ) / 2^114 < joint N₀ Q₀ N₀ (3839*Q₀) / (Q₀ : ℝ) ∧
    joint N₀ Q₀ N₀ (3839*Q₀) / (Q₀ : ℝ) < (1 : ℝ) / 2^113 := by
  have pos : (0 : ℝ) < Q₀ := by positivity
  constructor
  · exact (div_lt_div_of_pos_right ((min_le_right _ _).trans_lt error96.2) pos).trans_le
      (by norm_num)
  unfold joint
  constructor
  · refine (lt_div_iff₀ pos).mpr (lt_min (by norm_num) ?_)
    refine lt_trans ?_ (add_lt_add_left error96.1 _)
    norm_num [rate,work,min_def]
  · refine (div_lt_iff₀ pos).mpr ((min_le_right _ _).trans_lt ?_)
    refine lt_trans (add_lt_add_left error96.2 _) ?_
    norm_num [rate,work,min_def]

/-- The direct example reserves Q additional primitive calls beyond
publication and a final pair check. -/
theorem direct96 :
    let u := Q₀ + N₀ + 2*N₀ + 4
    (1 : ℝ) / 2^126 < direct N₀ Q₀ N₀ u N₀ / (Q₀ : ℝ) ∧
    direct N₀ Q₀ N₀ u N₀ / (Q₀ : ℝ) < (1 : ℝ) / 2^125 := by
  have pos : (0 : ℝ) < Q₀ := by positivity
  unfold direct
  constructor
  · refine (lt_div_iff₀ pos).mpr (lt_min (by norm_num) ?_)
    refine lt_trans ?_ (add_lt_add_left (add_lt_add_left (add_lt_add_left error96.1 _) _) _)
    norm_num [rate,min_def]
  · refine (div_lt_iff₀ pos).mpr ((min_le_right _ _).trans_lt ?_)
    refine lt_trans (add_lt_add_left (add_lt_add_left (add_lt_add_left error96.2 _) _) _) ?_
    norm_num [rate,min_def]

theorem saturation (n Q : ℕ) (large : 2^128 ≤ Q) : min 1 (error n Q) = 1 := by
  have hs : 2^128 ≤ Q + 1124*n := by omega
  have largeTerm : 1 ≤ marked (Q + 1124*n) := by
    have a : (2:ℝ)^128 ≤ ((Q + 1124*n : ℕ) : ℝ) := by exact_mod_cast hs
    unfold marked
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul a
      (a.trans (le_add_of_nonneg_right zero_le_one)) (by positivity) (by positivity))
      (Nat.cast_nonneg _))
    norm_num [radix]
  have hf : (0 : ℝ) ≤ ((factor * readLimit : ℚ) : ℝ) := le_trans (by positivity) readBounds.1
  have hp := privacyNonneg n Q
  apply min_eq_left
  unfold error
  exact le_add_of_nonneg_of_le (add_nonneg hp (by unfold coupling; positivity))
    (le_add_of_nonneg_of_le (by unfold algebra; positivity)
      (le_add_of_nonneg_of_le (by unfold birthday; positivity) largeTerm))

#print axioms error96
#print axioms normalised96
#print axioms direct96
#print axioms saturation
end V2Model.Work
