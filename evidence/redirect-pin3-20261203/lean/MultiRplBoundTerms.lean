import MultiRplBoundDefs

/-! Linear upper bounds for the two `m`-dependent FixE terms (`term2RootMulti`,
`term5SwapMulti`) on `w, s ≤ 2^100`, `c ≤ 2^20`, `m ≤ 2^20`, plus the two
tightness/failure counterexamples (`(0,0,0)` floor and `102`-bit failure at `(0,1,0)`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section
namespace ManySpend.MultiRplBound

open ManySpend.RplBound

theorem term2Multi_linear_bound (b : HonestCall.Budget) (m : Nat)
    (hw : b.work ≤ 2^100) (hs : b.submissions ≤ 2^100)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20) :
    term2RootMulti b m * (2 : ℚ)^100 ≤
      (2 : ℚ) / 10^4 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold term2RootMulti Nr NrJournal S_reads I_reads M_targets_multi P_labels_multi
  rw [kappa_eq]
  have hk := kernelC_1408_le_pow
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg _
  have hwU : (b.work : ℚ) ≤ (2 : ℚ)^100 := by exact_mod_cast hw
  have hsU : (b.submissions : ℚ) ≤ (2 : ℚ)^100 := by exact_mod_cast hs
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^20 := by exact_mod_cast hc
  have hmU : (m : ℚ) ≤ (2 : ℚ)^20 := by exact_mod_cast hm
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  set mq : ℚ := (m : ℚ)
  set nr : ℚ := ((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 : Nat) : ℚ)
  have hnr_eq : nr = w + 1252 * c + 2222 * s := by
    dsimp [nr, w, s, c]; push_cast; ring
  have hnr0 : 0 ≤ nr := by linarith
  have hnr_le1 : nr ≤ 2222 * (w + s + c) := by linarith
  have hnr_le2 : nr ≤ 2222 * (3 * (2 : ℚ)^100) := by linarith
  have hnr2 : nr ^ 2 ≤ 2222 * (w + s + c) * (2222 * (3 * (2 : ℚ)^100)) := by
    have := mul_le_mul hnr_le1 hnr_le2 hnr0 (by positivity)
    linarith [sq nr]
  have hcmU : c * mq ≤ (2 : ℚ)^40 := by
    have := mul_le_mul hcU hmU hm0 (by positivity)
    linarith
  have hcm_nr : c * mq * nr ≤ (2 : ℚ)^40 * (2222 * (w + s + c)) :=
    mul_le_mul hcmU hnr_le1 hnr0 (by positivity)
  have hA : ((b.calls * m * 3 : Nat) : ℚ) * (nr * AspisRR.RealCaseR.kernelC 1408) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^4 * (w + s + c) := by
    have hcast : ((b.calls * m * 3 : Nat) : ℚ) = 3 * (c * mq) := by dsimp [c, mq]; push_cast; ring
    rw [hcast]
    have h1 : 3 * (c * mq) * (nr * AspisRR.RealCaseR.kernelC 1408) ≤
        3 * (c * mq) * (nr * (1 / (2 : ℚ)^166)) := by
      gcongr
    have h2 : 3 * (c * mq) * (nr * (1 / (2 : ℚ)^166)) = (3 / (2 : ℚ)^166) * (c * mq * nr) := by ring
    linarith [h1, h2, hcm_nr]
  have hB : (6 * nr^2 / (256^32 : ℚ)) * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^6 * (w + s + c) := by
    have hpow : (256^32 : ℚ) = (2 : ℚ)^256 := by norm_num
    rw [hpow]
    linarith [hnr2]
  have hC : (nr * ((b.calls * (10464 * m) : Nat) : ℚ) / (2 : ℚ)^256) * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^6 * (w + s + c) := by
    have hcast : ((b.calls * (10464 * m) : Nat) : ℚ) = 10464 * (c * mq) := by dsimp [c, mq]; push_cast; ring
    rw [hcast]
    have : nr * (10464 * (c * mq)) = 10464 * (c * mq * nr) := by ring
    linarith [this, hcm_nr]
  have hD : (nr * 16842752 / (2 : ℚ)^256) * (2 : ℚ)^100 ≤ (1 : ℚ) / 10^6 * (w + s + c) := by
    linarith [hnr_le1]
  linarith

theorem term5Multi_linear_bound (b : HonestCall.Budget) (m : Nat)
    (hc : b.calls ≤ 2^20) (hm : m ≤ 2^20) :
    term5SwapMulti b m * (2 : ℚ)^100 ≤
      (1 : ℚ) / 10^5 * ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) := by
  unfold term5SwapMulti Nr NrJournal S_reads I_reads P_labels_multi
  rw [epsRead_eq, delta0_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ)^20 := by exact_mod_cast hc
  have hmU : (m : ℚ) ≤ (2 : ℚ)^20 := by exact_mod_cast hm
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  set mq : ℚ := (m : ℚ)
  have hcast : ((b.work + 1252 * b.calls + 1111 * b.submissions + b.submissions * 1111 +
      b.calls * (10464 * m) : Nat) : ℚ) = w + 1252 * c + 2222 * s + 10464 * (c * mq) := by
    dsimp [w, s, c, mq]; push_cast; ring
  rw [hcast]
  have hnr : w + 1252 * c + 2222 * s ≤ 2222 * (w + s + c) := by linarith
  have hc_nr : c * (w + 1252 * c + 2222 * s) ≤ (2 : ℚ)^20 * (2222 * (w + s + c)) :=
    mul_le_mul hcU hnr (by linarith) (by positivity)
  have hcmU : c * mq ≤ (2 : ℚ)^40 := by
    have := mul_le_mul hcU hmU hm0 (by positivity)
    linarith
  have hc_cm : c * (c * mq) ≤ c * (2 : ℚ)^40 :=
    mul_le_mul (le_refl c) hcmU (by positivity) hc0
  linarith

/-- Failure region 1 (zero budget): at `(0, 0, 0)`, `B_explicit_multi` has a
strictly positive constant floor `14811852 / 2^256 > 0` for every `m`. -/
theorem counterexample_zero_budget_multi (m : Nat) :
    (contractCount (mkBudget 0 0 0) : ℚ) / (2 : ℚ)^100 < B_explicit_multi (mkBudget 0 0 0) m 0 := by
  have h2 := term2RootMulti_nonneg (mkBudget 0 0 0) m
  have h3 := term3B4_nonneg (mkBudget 0 0 0)
  have h4 := term4B3w_nonneg (mkBudget 0 0 0)
  have h5 := term5SwapMulti_nonneg (mkBudget 0 0 0) m
  have h6 := term6Eps0_nonneg (mkBudget 0 0 0) 0
  have h1 : (14811852 : ℚ) / (2 : ℚ)^256 ≤ term1Klevel (mkBudget 0 0 0) := by
    unfold term1Klevel AspisRR.BlitzLevelBridge.Klevel NrJournal S_reads I_reads mkBudget
    rw [kappa_eq]; norm_num
  have hc0 : (contractCount (mkBudget 0 0 0) : ℚ) / (2 : ℚ)^100 = 0 := by
    unfold contractCount mkBudget; norm_num
  have hpos : (0 : ℚ) < (14811852 : ℚ) / (2 : ℚ)^256 := by norm_num
  rw [hc0]; unfold B_explicit_multi; linarith

/-- Tightness of the 101-bit exponent: `102` bits fails at `(0, 1, 0)` for every `m`,
because `2 * verifierCharge40 > 2^-102`. -/
theorem counterexample_102bit_fails_multi (m : Nat) :
    (contractCount (mkBudget 0 1 0) : ℚ) / (2 : ℚ)^102 < B_explicit_multi (mkBudget 0 1 0) m 0 := by
  have h2 := term2RootMulti_nonneg (mkBudget 0 1 0) m
  have h3 := term3B4_nonneg (mkBudget 0 1 0)
  have h4 := term4B3w_nonneg (mkBudget 0 1 0)
  have h5 := term5SwapMulti_nonneg (mkBudget 0 1 0) m
  have h6 := term6Eps0_nonneg (mkBudget 0 1 0) 0
  have h1 : (contractCount (mkBudget 0 1 0) : ℚ) / (2 : ℚ)^102 < term1Klevel (mkBudget 0 1 0) := by
    unfold term1Klevel AspisRR.BlitzLevelBridge.Klevel NrJournal S_reads I_reads contractCount mkBudget
    rw [kappa_eq]
    have hver := AspisNumeric.verifierCharge40_ge
    linarith
  unfold B_explicit_multi; linarith

end ManySpend.MultiRplBound
end
