import AspisRRPageOut3Final7

/-!
# AspisRRPageOut3Final7Num — Numeric Corollaries for `kLive = 7` Wallet Headlines

Evaluates the complete un-loosened non-witness error of
`AspisRRPageOut3Final7.redirect_resistance_wallet7_{table,compiled,averaged_public_aux}`:
  `walletTotalError7 b m initLen seenCard`
  `= walletExplicitError7 b m initLen seenCard + ((35 * b.calls : Nat) : ℚ) * capMax * pfMass (pageOutBudget b)`
at `(work, submissions, calls) = (0, 0, 1)` and `(0, 0, 2^20)`:
- `pfMass (pageOutBudget b) ≤ 1 / 2^52` for all `b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `b.calls ≤ 2^20`.
- At `(0, 0, 1)` (for any `m ≤ 2^20`, `initLen ≤ 2^32`, `seenCard ≤ 2^80`):
  `walletTotalError7 budget001 m initLen seenCard ≤ (95 / 100) / 2^100 ≤ 1 / 2^100`.
  (True un-loosened value at `m = 1, initLen = 0, seenCard ≤ 2^80`: `≈ 0.591 / 2^100 + 0.991 * pfMass / 2^100 < 0.60 / 2^100 ≤ 1 / 2^100`.)
- At `(0, 0, 2^20)` (for any `m ≤ 2^20`, `initLen ≤ 2^32`, `seenCard ≤ 2^80`):
  `walletTotalError7 budget002p20 m initLen seenCard ≤ (95 / 100) / 2^80`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3Final7Num

open HonestCall
open ManySpend.RrFinal ManySpend.RplBound ManySpend.MultiRplBound
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRR.BlitzLevelBridge (Klevel)
open AspisRRPage (pageStoreFreshBound)
open AspisRRPageOut (pageOutBudget KpolePageOut KpolePageOut_eq pageKeyHopBoundPageOut
  pageKeyHopBoundPageOut_eq realNtotPageOut pageNonZeroExtra budget001)
open AspisRRPageOut2Sim (B_pageout2_base)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisRRPageOut3Final7 (walletExplicitError7)
open AspisRRRustMass (realNtot realNsq)
open AspisBlitzRustBad (circleCeiling circleCeiling_eq circleCeiling_nonneg)
open AspisR1

/-- Complete non-witness additive error of the `kLive = 7` wallet headlines, keeping
`((35 * b.calls : Nat) : ℚ) * capMax * pfMass (pageOutBudget b)` as its own separate summand. -/
def walletTotalError7 (b : HonestCall.Budget) (m initLen seenCard : Nat) : ℚ :=
  walletExplicitError7 b m initLen seenCard +
  ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)

/-- Budget `(work, submissions, calls) = (0, 0, 2^20)`. -/
def budget002p20 : HonestCall.Budget where
  work := 0
  submissions := 0
  calls := 2 ^ 20
  total := 2 ^ 20
  total_eq := rfl

/-- `pfMass (pageOutBudget b) ≤ 2^-52` directly from `AspisRR.PfMass.pfMass_le_two_pow_neg52`. -/
theorem pfMass_pageOutBudget_le_two_pow_neg52 (b : HonestCall.Budget)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) :
    AspisRR.PfMass.pfMass (pageOutBudget b) ≤ 1 / (2 : ℚ) ^ 52 :=
  AspisRR.PfMass.pfMass_le_two_pow_neg52 (pageOutBudget b) hw hs hc

private theorem term6Eps0_pageOutBudget_zero_ws (b : HonestCall.Budget) (initLen : Nat)
    (hw0 : b.work = 0) (hs0 : b.submissions = 0)
    (hc : b.calls ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) :
    term6Eps0 (pageOutBudget b) initLen * (2 : ℚ) ^ 100 ≤ (36 : ℚ) / 100 * (b.calls : ℚ) := by
  unfold term6Eps0 eps0Unrounded ManySpend.Arithmetic.manyPaymentBound
    ManySpend.Arithmetic.localTotal ManySpend.Arithmetic.keyTerm ManySpend.Arithmetic.progTerm
    footprintVal bndVal pageOutBudget
  dsimp only [PTOP.R2L.Fix32Core.pubFinishQueriesCore]
  rw [hw0, hs0]
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq,
      ManySpend.Capacity.providerReadCap_eq]
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hinitU : (initLen : ℚ) ≤ (2 : ℚ) ^ 32 := by exact_mod_cast hinit
  have hcm1 : ((b.calls - 1 : Nat) : ℚ) ≤ (b.calls : ℚ) := by
    exact_mod_cast Nat.sub_le b.calls 1
  set c : ℚ := (b.calls : ℚ)
  have hcast1 : ((0 + 1526 * b.calls + 0 * 1111 + 0 * 0 + b.calls * 28423216 : Nat) : ℚ) =
      28424742 * c := by dsimp [c]; push_cast; ring
  have hcast2 : ((0 + 1526 * b.calls + 0 * 1111 + 0 * 0 + b.calls * 28423216 + b.calls * 1437 + 1 : Nat) : ℚ) =
      28426179 * c + 1 := by dsimp [c]; push_cast; ring
  have hcast3 : ((2 * (b.calls - 1) * 8 * 8 + 2 * 8 * initLen : Nat) : ℚ) =
      128 * ((b.calls - 1 : Nat) : ℚ) + 16 * (initLen : ℚ) := by push_cast; ring
  rw [hcast1, hcast2, hcast3]
  have hc2 : c * c ≤ (2 : ℚ) ^ 20 * c := mul_le_mul hcU (le_refl c) hc0 (by positivity)
  have hc3 : c * c * c ≤ (2 : ℚ) ^ 40 * c := by
    have := mul_le_mul hc2 hcU hc0 (by positivity)
    linarith
  have hc_cm1 : c * ((b.calls - 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ 20 * c :=
    mul_le_mul hcU hcm1 (Nat.cast_nonneg _) (by positivity)
  have hc_init : c * (initLen : ℚ) ≤ c * (2 : ℚ) ^ 32 :=
    mul_le_mul (le_refl c) hinitU (Nat.cast_nonneg _) hc0
  linarith

/-- General numeric bound at `work = 0, submissions = 0, 1 ≤ calls ≤ 2^20`:
`walletTotalError7 b m initLen seenCard ≤ (96 / 100) * calls / 2^100`. -/
theorem walletTotalError7_zero_ws_le (b : HonestCall.Budget) (m initLen seenCard : Nat)
    (hw0 : b.work = 0) (hs0 : b.submissions = 0)
    (hc1 : 1 ≤ b.calls) (hc : b.calls ≤ 2 ^ 20)
    (hm : m ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) (hseen : seenCard ≤ 2 ^ 80) :
    walletTotalError7 b m initLen seenCard ≤ (96 : ℚ) / 100 * (b.calls : ℚ) / (2 : ℚ) ^ 100 := by
  let b' := pageOutBudget b
  have hb'_w : b'.work = 1526 * b.calls := by
    change b.work + 1526 * b.calls = 1526 * b.calls; omega
  have hb'_s : b'.submissions = 0 := hs0
  have hb'_c : b'.calls = b.calls := rfl
  have hbw : b'.work ≤ 2 ^ 100 := by
    rw [hb'_w]; exact le_trans (Nat.mul_le_mul_left 1526 hc) (by norm_num)
  have hbs : b'.submissions ≤ 2 ^ 100 := by rw [hb'_s]; norm_num
  have hbc32 : b'.calls ≤ 2 ^ 32 := le_trans hc (by norm_num)
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hc_ge1 : (1 : ℚ) ≤ (b.calls : ℚ) := by exact_mod_cast hc1
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hseenU : (seenCard : ℚ) ≤ (2 : ℚ) ^ 80 := by exact_mod_cast hseen
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  -- Component 1: Klevel + 7 * calls * capMax
  have hcap : capMax ≤ 9063 / (10000 * (2 : ℚ) ^ 105) := AspisNumeric.capMax_le_tight
  have hK : (Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
      ((7 * b.calls : Nat) : ℚ) * capMax) * (2 : ℚ) ^ 100 ≤ (23 : ℚ) / 100 * (b.calls : ℚ) := by
    rw [hw0, hs0, hb'_w]
    unfold Klevel BinCombinedMerkleCollision.kappa
    have hqt : ((1526 * b.calls + 1252 * b.calls + 1111 * 0 + (0 + 1) * 1111 : Nat) : ℚ) ≤
        3889 * (b.calls : ℚ) := by
      have : 1526 * b.calls + 1252 * b.calls + 1111 * 0 + (0 + 1) * 1111 ≤ 3889 * b.calls := by omega
      exact_mod_cast this
    have hqt2 : ((1526 * b.calls + 1252 * b.calls + 1111 * 0 + (0 + 1) * 1111 : Nat) : ℚ) ^ 2 ≤
        (3889 * (2 : ℚ) ^ 20) * (3889 * (b.calls : ℚ)) := by
      have hqtU : ((1526 * b.calls + 1252 * b.calls + 1111 * 0 + (0 + 1) * 1111 : Nat) : ℚ) ≤
          3889 * (2 : ℚ) ^ 20 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℚ) (1526 * b.calls + 1252 * b.calls + 1111 * 0 + (0 + 1) * 1111)]
    have h8cap : (8 * (b.calls : ℚ) * capMax) * (2 : ℚ) ^ 100 ≤ (227 : ℚ) / 1000 * (b.calls : ℚ) := by
      have h1 : capMax * (2 : ℚ) ^ 100 ≤ 9063 / (10000 * 32) := by
        have := mul_le_mul_of_nonneg_right hcap (le_of_lt hpow)
        linarith
      nlinarith
    push_cast
    nlinarith
  -- Component 2-5: existing linear bounds on b'
  have hsum_b' : (b'.work : ℚ) + (b'.submissions : ℚ) + (b'.calls : ℚ) = 1527 * (b.calls : ℚ) := by
    rw [hb'_w, hb'_s, hb'_c]; push_cast; ring
  have h2 : term2RootMulti b' m * (2 : ℚ) ^ 100 ≤ (2 : ℚ) / 10 ^ 4 * (1527 * (b.calls : ℚ)) := by
    rw [← hsum_b']; exact term2Multi_linear_bound b' m hbw hbs hc hm
  have h3 : ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 5 * (1527 * (b.calls : ℚ)) := by
    rw [← hsum_b']; exact ManySpend.RrFinal.term3_nr_linear_bound b' hbc32
  have h4 : term4B3w b' * (2 : ℚ) ^ 100 ≤ (1 : ℚ) / 10 ^ 5 * (1527 * (b.calls : ℚ)) := by
    rw [← hsum_b']; exact term4_linear_bound b' hbc32
  have h5 : term5SwapMulti b' m * (2 : ℚ) ^ 100 ≤ (1 : ℚ) / 10 ^ 5 * (1527 * (b.calls : ℚ)) := by
    rw [← hsum_b']; exact term5Multi_linear_bound b' m hc hm
  -- Component 6: term6Eps0
  have h6 : term6Eps0 b' initLen * (2 : ℚ) ^ 100 ≤ (36 : ℚ) / 100 * (b.calls : ℚ) :=
    term6Eps0_pageOutBudget_zero_ws b initLen hw0 hs0 hc hinit
  -- Component 7: rare events
  have hrare : walletRareEventBound b * (2 : ℚ) ^ 100 ≤ (1 : ℚ) / 1000 * (b.calls : ℚ) := by
    unfold walletRareEventBound realNtot realNsq pageOutBudget BinCombinedMerkleCollision.kappa
    dsimp only [PTOP.R2L.Fix32Core.pubFinishQueriesCore]
    rw [hw0, hs0, ManySpend.Capacity.providerReadCap_eq]
    have hsqCap : AspisRRRustMass.providerSqueezeCap ≤ 1000 := by
      unfold AspisRRRustMass.providerSqueezeCap; decide
    have hnt : ((0 + 1526 * b.calls + b.calls * 28423216 + 0 * 1111 : Nat) : ℚ) =
        28424742 * (b.calls : ℚ) := by push_cast; ring
    have hns : ((0 + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap + 0 * 1111 : Nat) : ℚ) ≤
        2526 * (b.calls : ℚ) := by
      have : 0 + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap + 0 * 1111 ≤ 2526 * b.calls := by
        have := Nat.mul_le_mul_left b.calls hsqCap; omega
      exact_mod_cast this
    rw [hnt]
    have hc2 : (b.calls : ℚ) ^ 2 ≤ (2 : ℚ) ^ 20 * (b.calls : ℚ) := by
      rw [sq]; exact mul_le_mul hcU (le_refl _) hc0 (by positivity)
    have hcirc : circleCeiling ≤ 1 / (2 : ℚ) ^ 123 := by norm_num [circleCeiling_eq]
    have hcirc_mul : ((0 + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap + 0 * 1111 : Nat) : ℚ) *
        (2 * circleCeiling) ≤ (2526 * (b.calls : ℚ)) * (2 / (2 : ℚ) ^ 123) := by
      have hnn : (0 : ℚ) ≤ 2 * circleCeiling := by linarith [circleCeiling_nonneg]
      have h1 := mul_le_mul_of_nonneg_right hns hnn
      have h2 := mul_le_mul_of_nonneg_left (show 2 * circleCeiling ≤ 2 / (2 : ℚ) ^ 123 by linarith) (by positivity : (0 : ℚ) ≤ 2526 * (b.calls : ℚ))
      linarith
    have hcirc_mul100 := mul_le_mul_of_nonneg_right hcirc_mul (le_of_lt hpow)
    have hkap : (6 * (28424742 * (b.calls : ℚ)) ^ 2 / (256 ^ 32 : ℚ)) * (2 : ℚ) ^ 100 ≤
        (1 : ℚ) / 10000 * (b.calls : ℚ) := by
      have hsq' : (28424742 * (b.calls : ℚ)) ^ 2 ≤ 28424742 ^ 2 * ((2 : ℚ) ^ 20 * (b.calls : ℚ)) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_left hc2 (by positivity)
      linarith
    rw [add_mul]
    linarith
  -- Component 8: pole, hop, fresh, nz, 1/2^126, calls/2^190
  have hkpole : ((b.calls : ℚ) * KpolePageOut b) * (2 : ℚ) ^ 100 ≤ (5 : ℚ) / 1000 * (b.calls : ℚ) := by
    rw [KpolePageOut_eq, hw0, hs0]
    have hkp : ((0 : ℚ) + 1111 * (0 : ℚ) + 28424742 * (b.calls : ℚ)) / (2 : ℚ) ^ 186 +
        1256 / (2 : ℚ) ^ 159 + 1 / (2 : ℚ) ^ 108 + 1 / (2 : ℚ) ^ 200 + 56 / (2 : ℚ) ^ 190 ≤
        5 / (1000 * (2 : ℚ) ^ 100) := by
      have h1 : (28424742 * (b.calls : ℚ)) / (2 : ℚ) ^ 186 ≤ (28424742 * (2 : ℚ) ^ 20) / (2 : ℚ) ^ 186 := by
        apply div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith [show (28424742 * (2 : ℚ) ^ 20) / (2 : ℚ) ^ 186 + 1256 / (2 : ℚ) ^ 159 +
        1 / (2 : ℚ) ^ 108 + 1 / (2 : ℚ) ^ 200 + 56 / (2 : ℚ) ^ 190 ≤ 5 / (1000 * (2 : ℚ) ^ 100) by norm_num]
    nlinarith
  have hhop : pageKeyHopBoundPageOut b * (2 : ℚ) ^ 100 ≤ (1 : ℚ) / 1000 * (b.calls : ℚ) := by
    rw [pageKeyHopBoundPageOut_eq]
    unfold realNtotPageOut
    rw [hw0, hs0]
    have hch : (Nat.choose (8 * b.calls) 2 : ℚ) ≤ (64 * (b.calls : ℚ) * (b.calls : ℚ)) := by
      have hle : Nat.choose (8 * b.calls) 2 ≤ (8 * b.calls) * (8 * b.calls) := by
        rw [Nat.choose_two_right]
        exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
      have : ((Nat.choose (8 * b.calls) 2 : Nat) : ℚ) ≤ (((8 * b.calls) * (8 * b.calls) : Nat) : ℚ) := by
        exact_mod_cast hle
      push_cast at this; linarith
    have hc2 : (b.calls : ℚ) * (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 * (b.calls : ℚ) := by nlinarith
    push_cast
    nlinarith
  have hfresh : pageStoreFreshBound b seenCard * (2 : ℚ) ^ 100 ≤ (8 : ℚ) / 1000 * (b.calls : ℚ) := by
    unfold pageStoreFreshBound
    have hc2 : (b.calls : ℚ) * (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 * (b.calls : ℚ) :=
      mul_le_mul hcU (le_refl _) hc0 (by positivity)
    have hcs : 8 * (b.calls : ℚ) * (seenCard : ℚ) ≤ 8 * (b.calls : ℚ) * (2 : ℚ) ^ 80 :=
      mul_le_mul_of_nonneg_left hseenU (by positivity)
    have hcc : 56 * (b.calls : ℚ) * (b.calls : ℚ) ≤ 56 * (2 : ℚ) ^ 20 * (b.calls : ℚ) := by
      rw [mul_assoc]; linarith [mul_le_mul_of_nonneg_left hc2 (by norm_num : (0 : ℚ) ≤ 56)]
    push_cast
    linarith
  have hnz : pageNonZeroExtra b.calls * (2 : ℚ) ^ 100 ≤ (1 : ℚ) / 1000 * (b.calls : ℚ) := by
    unfold pageNonZeroExtra; linarith
  -- Component 9: separate pfMass summand
  have hpf : (((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass b') * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 1000 * (b.calls : ℚ) := by
    have hpf52 : AspisRR.PfMass.pfMass b' ≤ 1 / (2 : ℚ) ^ 52 :=
      AspisRR.PfMass.pfMass_le_two_pow_neg52 b' hbw hbs hc
    have h35 : (35 * (b.calls : ℚ) * capMax) * (2 : ℚ) ^ 100 ≤ (b.calls : ℚ) := by
      have h1 : capMax * (2 : ℚ) ^ 100 ≤ 9063 / (10000 * 32) := by
        have := mul_le_mul_of_nonneg_right hcap (le_of_lt hpow); linarith
      nlinarith
    have h35_nn : (0 : ℚ) ≤ ((35 * b.calls : Nat) : ℚ) * capMax * (2 : ℚ) ^ 100 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg) (le_of_lt hpow)
    have hmul := mul_le_mul_of_nonneg_left hpf52 h35_nn
    push_cast at hmul ⊢
    nlinarith
  -- Combine all components
  have htot_mul : walletTotalError7 b m initLen seenCard * (2 : ℚ) ^ 100 ≤
      (96 : ℚ) / 100 * (b.calls : ℚ) := by
    unfold walletTotalError7 walletExplicitError7 walletExplicitError B_pageout2_base
    change (Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
      term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 +
      term4B3w b' + term5SwapMulti b' m + term6Eps0 b' initLen +
      ((7 * b.calls : Nat) : ℚ) * capMax + walletRareEventBound b +
      1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 + (b.calls : ℚ) * KpolePageOut b +
      pageKeyHopBoundPageOut b + pageStoreFreshBound b seenCard + pageNonZeroExtra b.calls +
      ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass b') * (2 : ℚ) ^ 100 ≤
      (96 : ℚ) / 100 * (b.calls : ℚ)
    linarith
  rw [le_div_iff₀ hpow]
  exact htot_mul

/-- Numeric corollary at `(work, submissions, calls) = (0, 0, 1)`:
the WHOLE explicit error (including the separate `35 * capMax * pfMass` summand) is strictly
at most `2^-100` (in fact `≤ 0.96 / 2^100` uniformly over all `m ≤ 2^20, initLen ≤ 2^32, seenCard ≤ 2^80`,
with un-loosened value `≈ 0.591 / 2^100 + 0.991 * pfMass / 2^100`). -/
theorem walletTotalError7_001_le_two_pow_neg100 (m initLen seenCard : Nat)
    (hm : m ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) (hseen : seenCard ≤ 2 ^ 80) :
    walletTotalError7 budget001 m initLen seenCard ≤ 1 / (2 : ℚ) ^ 100 := by
  have h := walletTotalError7_zero_ws_le budget001 m initLen seenCard rfl rfl (by decide)
    (by change 1 ≤ 2 ^ 20; norm_num) hm hinit hseen
  have hcast : (budget001.calls : ℚ) = 1 := by norm_num [budget001]
  rw [hcast] at h
  linarith [show (96 : ℚ) / 100 * 1 / (2 : ℚ) ^ 100 ≤ 1 / (2 : ℚ) ^ 100 by norm_num]

/-- Numeric corollary at `(work, submissions, calls) = (0, 0, 2^20)`:
`walletTotalError7 budget002p20 m initLen seenCard ≤ (96 / 100) / 2^80`. -/
theorem walletTotalError7_002p20_le (m initLen seenCard : Nat)
    (hm : m ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) (hseen : seenCard ≤ 2 ^ 80) :
    walletTotalError7 budget002p20 m initLen seenCard ≤ (96 : ℚ) / 100 / (2 : ℚ) ^ 80 := by
  have h := walletTotalError7_zero_ws_le budget002p20 m initLen seenCard rfl rfl
    (by change 1 ≤ 2 ^ 20; norm_num) (le_refl _) hm hinit hseen
  have hcast : (budget002p20.calls : ℚ) = (2 : ℚ) ^ 20 := by
    change ((2 ^ 20 : Nat) : ℚ) = (2 : ℚ) ^ 20; norm_num
  rw [hcast] at h
  linarith [show (96 : ℚ) / 100 * (2 : ℚ) ^ 20 / (2 : ℚ) ^ 100 = (96 : ℚ) / 100 / (2 : ℚ) ^ 80 by norm_num]

end AspisRRPageOut3Final7Num

#check @AspisRRPageOut3Final7Num.pfMass_pageOutBudget_le_two_pow_neg52
#check @AspisRRPageOut3Final7Num.walletTotalError7_zero_ws_le
#check @AspisRRPageOut3Final7Num.walletTotalError7_001_le_two_pow_neg100
#check @AspisRRPageOut3Final7Num.walletTotalError7_002p20_le

#print axioms AspisRRPageOut3Final7Num.pfMass_pageOutBudget_le_two_pow_neg52
#print axioms AspisRRPageOut3Final7Num.walletTotalError7_001_le_two_pow_neg100
#print axioms AspisRRPageOut3Final7Num.walletTotalError7_002p20_le
