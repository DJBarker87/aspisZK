import d1campaign.Joint

noncomputable section
namespace V2Model.D1Route.Campaign
open FG FG.Capacity FG.Chain FG.Routed Redirect3 V2.Redirect2 V2.Campaign V2.Cost2.Security
open V2.ZK3.Campaign.Seeded.Online.Wire.Joint
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option exponentiation.threshold 768

local notation "N" => (2 ^ 20 : ℕ)
local notation "Offers" => (2 ^ 40 : ℕ)
local notation "Q" => (2 ^ 96 : ℕ)
def allowance := auxCeiling N N Offers (8*N) (3*N)
local notation "t" => (Q + allowance)

theorem counts :
    2972*N = 3116367872 ∧ 57*Offers = 62672162783232 ∧
    3*(8*N) + N + 6*N = 32505856 ∧ 2*(3*N + Offers) = 2199029547008 ∧
    3*(Offers + 3*N) = 3298544320512 ∧ allowance = 68172885524480 ∧
    5912*(Q+1124*N) + 99014419355*Offers = 468396896893198269258311244185600 ∧
    t + 6 < 2^128 := by decide

theorem key96 :
    (1 : ℝ)/2^67 < keyCost (N+5*N) N Offers t 6 ∧ keyCost (N+5*N) N Offers t 6 < (1 : ℝ)/2^66 := by
  norm_num [keyCost, exclusions, allowance, auxCeiling, V2.Sound.p]

theorem curves96 :
    (crBound (t+4) : ℝ) < (1 : ℝ)/2^117 ∧
    (saltCRBound (t+6) : ℝ) < (1 : ℝ)/2^115 := by
  have a : crBound (t+4) < (1 : ℚ)/2^117 := by
    rw [crBound, ite_eq_left (by norm_num [pM, allowance, auxCeiling]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM, allowance, auxCeiling])
  have b : saltCRBound (t+6) < (1 : ℚ)/2^115 := by
    rw [saltCRBound, ite_eq_left (by norm_num [pM, allowance, auxCeiling]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM, allowance, auxCeiling])
  exact ⟨by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a,
    by simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b⟩

theorem recovery96 :
    Work.error N Q < (659000012 : ℝ)/10^9/2^37 := by
  have priv : pin3PrivacyBound N Q 0 0 < (1 : ℝ)/2^130 := by
    rw [Live.pin3PrivacyBound_eq]
    exact zeroAllowancesD1.2.trans (by norm_num)
  have factor : V2.Sound.RO.factor < 1 + 1 / (2 : ℚ)^95 := by
    linarith only [V2.Sound.RO.factor_small]
  have read : V2.Sound.RO.factor * V2.Sound.readLimit < (6590000001 / 10^10 : ℚ)/2^133 := by
    exact (mul_lt_mul_of_pos_right factor
      (by norm_num [V2.Sound.readLimit,V2.Sound.unit133])).trans_le
        (by norm_num [V2.Sound.readLimit,V2.Sound.unit133])
  have upper : ((V2.Sound.RO.factor * V2.Sound.readLimit : ℚ) : ℝ) <
      (6590000001 / 10^10 : ℝ)/2^133 := by
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr read
  have alg := mul_lt_mul_of_pos_left upper (show (0 : ℝ) < ((Q + 1124*N : ℕ) : ℝ) by positivity)
  unfold Work.error Work.algebra
  refine lt_trans (add_lt_add (add_lt_add_left priv _) (add_lt_add_left alg _)) ?_
  norm_num [Work.birthday, Work.marked, Work.coupling, Nat.choose_two_right, V2.Sound.RO.radix]

/-- Q times the fifth root of 2^(-668) is a strict upper bound.
The rational enclosure avoids transcendental evaluation in the kernel. -/
theorem joint96 (curve : ℕ → ℚ) (binding : (curve (t+6) : ℝ) ≤ (1 : ℝ)/2^115) :
    jointBound N Q allowance (keyCost (N+5*N) N Offers t 6) curve <
      (659000014 : ℝ)/10^9/2^37 := by
  refine (min_le_right _ _).trans_lt ?_
  linarith only [recovery96, key96.2, curves96.1, curves96.2, binding]

theorem normalised96 {x : ℝ} (pos : 0 ≤ x) (cap : x ≤ (659000014 : ℝ)/10^9/2^37) :
    (x / (2:ℝ)^96)^5 < 1 / (2:ℝ)^668 := by
  apply (pow_le_pow_left₀ (div_nonneg pos (by positivity))
    (div_le_div_of_nonneg_right cap (by positivity)) 5).trans_lt
  rw [show 668 = 133*5 + 3 by decide, pow_add, pow_mul,
    show (659000014 : ℝ)/10^9/2^37/2^96 = (659000014/10^9)/2^133 by norm_num, div_pow]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  rw [← mul_assoc, mul_right_comm]
  exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)

theorem shaScale :
    Work.birthday (2^128) = ((2:ℝ)^128 - 1)/2^129 ∧
    1 < Work.marked (2^128) := by
  norm_num [Work.birthday, Work.marked, Nat.choose_two_right, V2.Sound.RO.radix]

#print axioms counts
#print axioms key96
#print axioms curves96
#print axioms recovery96
#print axioms joint96
#print axioms normalised96
#print axioms shaScale
end V2Model.D1Route.Campaign
