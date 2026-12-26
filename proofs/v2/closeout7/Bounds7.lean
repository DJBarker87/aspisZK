import Stages7

noncomputable section
namespace V2.Closeout7
open Sound Sound.RO Sound.RO.Exchange Coupling.Seven Compose
open scoped Classical V2.Sound.Concrete
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000

theorem submission_nonneg : 0 ≤ submission := by
  have hr : 0 ≤ R := Finset.sum_nonneg fun i _ => cost_nonneg i
  unfold submission
  exact add_nonneg (add_nonneg (add_nonneg hr (mul_nonneg (by norm_num)
    (add_nonneg (cost_nonneg _) (cost_nonneg _)))) (mul_nonneg (by norm_num) (cost_nonneg _)))
    (mul_nonneg (by norm_num) (cost_nonneg _))

theorem submission_le : submission ≤ 997/1000 * unit133 := by
  have ha : atom ≤ (21/20) / 2^155 := (le_div_iff₀ (by positivity)).mpr atom_scaled
  have hc := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℚ) ≤ 3724) atom_nonneg)
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℚ) ≤ 3724)) 2
  have hr := submission_bound
  unfold submitLimit unit133 at hr
  unfold submission
  simp only [Sound.cost, rowCost, unit133]
  linarith only [hr, ha, hc]

theorem error_nonneg (Q k L : ℕ) : 0 ≤ error Q k L := by
  have hf : 0 ≤ factor := zero_le_one.trans (by
    unfold factor
    exact le_trans (le_max_left _ _) (le_max_left _ _))
  have hs := submission_nonneg
  unfold error allowance J readLimit unit133
  positivity

theorem error_single {L : ℕ} (hl : L ≤ 1369) : error 0 1 L < unit133 := by
  have hj : J L ≤ J 1369 := by
    unfold J
    have hh := Nat.choose_le_choose 2 hl
    gcongr
  have hf : factor ≤ 1001/1000 := by linarith only [factor_small]
  have h := mul_le_mul hf submission_le submission_nonneg (by norm_num)
  simp only [error, allowance, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one, one_mul]
  refine (add_le_add h hj).trans_lt ?_
  rw [J, Nat.choose_two_right, unit133]
  norm_num

theorem privacy_single {r : ℕ} (hr : r ≤ 1369) : distance 1 r ≤ privacyLimitWithSeed := by
  unfold distance privacyLimitWithSeed seedCollisionLoss
  refine add_le_add ((ZK3.Campaign.Seeded.Online.Wire.Joint.campaignBound_mono ?_ ?_ ?_ ?_).trans
    ZK3.Campaign.Seeded.Online.Wire.Joint.owner_campaignBound_enclosure.2.le) ?_
  all_goals norm_num [Coupling.R3.cost, radix]
  omega

theorem privacy_bits : privacyLimitWithSeed < (2:ℝ) ^ (-(3256:ℝ)/25) := by
  have h : privacyLimitWithSeed * 2^130 < (846:ℝ)/1000 := by
    norm_num [privacyLimitWithSeed, seedCollisionLoss]
  have p : 0 ≤ privacyLimitWithSeed := by unfold privacyLimitWithSeed seedCollisionLoss; positivity
  have a := pow_le_pow_left₀ (mul_nonneg p (by positivity)) h.le 25
  have small : (846/1000:ℝ)^25 < 1/2^6 := by norm_num
  have eq : ((2:ℝ) ^ (-(3256:ℝ)/25) * 2^130)^25 = 1/2^6 := by
    rw [← Real.rpow_natCast (2:ℝ) 130, ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
      ← Real.rpow_natCast _ 25, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  by_contra! ge
  have b := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ge
    (by positivity : (0:ℝ) ≤ 2^130)) 25
  rw [eq] at b
  exact small.not_ge (b.trans a)

#print axioms error_single
#print axioms privacy_single
#print axioms privacy_bits
end V2.Closeout7
