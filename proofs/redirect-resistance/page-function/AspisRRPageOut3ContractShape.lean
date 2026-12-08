import AspisRRPageOut3Final7Num

/-!
# AspisRRPageOut3ContractShape — Contract-Shape Linear Corollary for `kLive = 7`

Proves, over the ENTIRE stated range
`b.work + 1526 * b.calls ≤ 2^100`, `b.submissions ≤ 2^100`, `1 ≤ b.calls ≤ 2^20`,
`m ≤ 2^20`, `initLen ≤ 2^32`, `seenCard ≤ 2^80`:
1. `walletTotalError7_linear_bound`:
   `walletTotalError7 b m initLen seenCard ≤ (cw * b.work + cs * b.submissions + cc * b.calls) / 2^100`
   with explicit rational constants `cw, cs, cc ≤ 1` derived term-by-term.
2. `walletTotalError7_contract_shape`:
   `walletTotalError7 b m initLen seenCard ≤ (b.work + b.submissions + b.calls) / 2^100`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace AspisRRPageOut3ContractShape

open HonestCall
open ManySpend.RrFinal ManySpend.RplBound ManySpend.MultiRplBound
open AspisPerStep.RowStarts (capMax capMax_nonneg)
open AspisRR.BlitzLevelBridge (Klevel)
open AspisRRPage (pageStoreFreshBound)
open AspisRRPageOut (pageOutBudget KpolePageOut KpolePageOut_eq pageKeyHopBoundPageOut
  pageKeyHopBoundPageOut_eq realNtotPageOut pageNonZeroExtra)
open AspisRRPageOut2Sim (B_pageout2_base)
open AspisRRPageOut3Final (walletRareEventBound walletExplicitError)
open AspisRRPageOut3Final7 (walletExplicitError7)
open AspisRRPageOut3Final7Num (walletTotalError7 pfMass_pageOutBudget_le_two_pow_neg52)
open AspisRRRustMass (realNtot realNsq)
open AspisBlitzRustBad (circleCeiling circleCeiling_eq circleCeiling_nonneg)
open AspisR1

private theorem pageOutBudget_sum_eq (b : HonestCall.Budget) :
    ((pageOutBudget b).work : ℚ) + ((pageOutBudget b).submissions : ℚ) + ((pageOutBudget b).calls : ℚ) =
      (b.work : ℚ) + (b.submissions : ℚ) + 1527 * (b.calls : ℚ) := by
  dsimp [pageOutBudget, PTOP.R2L.Fix32Core.pubFinishQueriesCore]
  push_cast
  ring

/-- Term 1: `Klevel` linear bound over the whole stated range. -/
theorem Klevel_linear_bound (b : HonestCall.Budget)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc1 : 1 ≤ b.calls) (hc : b.calls ≤ 2 ^ 20) :
    Klevel b.work b.calls ((pageOutBudget b).work + 1252 * b.calls + 1111 * b.submissions) b.submissions *
        (2 : ℚ) ^ 100 ≤
      (28322 : ℚ) / 10 ^ 6 * (b.work : ℚ) +
      (301361 : ℚ) / 10 ^ 6 * (b.submissions : ℚ) +
      (28322 : ℚ) / 10 ^ 6 * (b.calls : ℚ) := by
  unfold Klevel BinCombinedMerkleCollision.kappa pageOutBudget
  dsimp only [PTOP.R2L.Fix32Core.pubFinishQueriesCore]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have hcap : capMax ≤ 9063 / (10000 * (2 : ℚ) ^ 105) := AspisNumeric.capMax_le_tight
  have hvc : AspisRowStarts40.verifierCharge40 ≤ 15068 / (100000 * (2 : ℚ) ^ 100) :=
    AspisNumeric.verifierCharge40_le_tight
  have hcap100 : capMax * (2 : ℚ) ^ 100 ≤ 9063 / 320000 := by
    have := mul_le_mul_of_nonneg_right hcap (le_of_lt hpow)
    linarith
  have hvc100 : AspisRowStarts40.verifierCharge40 * (2 : ℚ) ^ 100 ≤ 15068 / 100000 := by
    have := mul_le_mul_of_nonneg_right hvc (le_of_lt hpow)
    linarith
  have hwc_cap : (((b.work : ℚ) + (b.calls : ℚ)) * capMax) * (2 : ℚ) ^ 100 ≤
      (9063 : ℚ) / 320000 * ((b.work : ℚ) + (b.calls : ℚ)) := by
    have hnn : (0 : ℚ) ≤ (b.work : ℚ) + (b.calls : ℚ) := by linarith
    nlinarith
  have hs_vc : (2 * (b.submissions : ℚ) * AspisRowStarts40.verifierCharge40) * (2 : ℚ) ^ 100 ≤
      (30136 : ℚ) / 100000 * (b.submissions : ℚ) := by
    nlinarith
  set X : Nat := b.work + 1526 * b.calls + 1252 * b.calls + 1111 * b.submissions +
    (b.submissions + 1) * 1111
  have hX_le : (X : ℚ) ≤ (b.work : ℚ) + 3889 * (b.calls : ℚ) + 2222 * (b.submissions : ℚ) := by
    have hnat : X ≤ b.work + 3889 * b.calls + 2222 * b.submissions := by dsimp [X]; omega
    have hq : (X : ℚ) ≤ ((b.work + 3889 * b.calls + 2222 * b.submissions : Nat) : ℚ) := by
      exact_mod_cast hnat
    push_cast at hq
    exact hq
  have hwU : (b.work : ℚ) + 1526 * (b.calls : ℚ) ≤ (2 : ℚ) ^ 100 := by
    have hq : ((b.work + 1526 * b.calls : Nat) : ℚ) ≤ ((2 ^ 100 : Nat) : ℚ) := by exact_mod_cast hw
    push_cast at hq
    exact hq
  have hsU : (b.submissions : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hs
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hX_U : (X : ℚ) ≤ 2224 * (2 : ℚ) ^ 100 := by linarith
  have hX2 : (X : ℚ) ^ 2 ≤
      (2224 * (2 : ℚ) ^ 100) * ((b.work : ℚ) + 3889 * (b.calls : ℚ) + 2222 * (b.submissions : ℚ)) := by
    nlinarith [Nat.cast_nonneg (α := ℚ) X]
  linarith

/-- Term 2: `term2RootMulti` linear bound at `pageOutBudget b`. -/
theorem term2RootMulti_linear_bound (b : HonestCall.Budget) (m : Nat)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) (hm : m ≤ 2 ^ 20) :
    term2RootMulti (pageOutBudget b) m * (2 : ℚ) ^ 100 ≤
      (2 : ℚ) / 10 ^ 4 * (b.work : ℚ) +
      (2 : ℚ) / 10 ^ 4 * (b.submissions : ℚ) +
      (3054 : ℚ) / 10 ^ 4 * (b.calls : ℚ) := by
  have h := term2Multi_linear_bound (pageOutBudget b) m hw hs hc hm
  rw [pageOutBudget_sum_eq] at h
  linarith

/-- Term 3: `B4Prime` linear bound at `pageOutBudget b`. -/
theorem B4Prime_linear_bound (b : HonestCall.Budget) (hc : b.calls ≤ 2 ^ 20) :
    ManySpend.Rpl.B4.B4Prime b.calls (Nr (pageOutBudget b)) 120 * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 5 * (b.work : ℚ) +
      (1 : ℚ) / 10 ^ 5 * (b.submissions : ℚ) +
      (1527 : ℚ) / 10 ^ 5 * (b.calls : ℚ) := by
  have hbc32 : (pageOutBudget b).calls ≤ 2 ^ 32 := le_trans hc (by norm_num)
  have h := ManySpend.RrFinal.term3_nr_linear_bound (pageOutBudget b) hbc32
  rw [pageOutBudget_sum_eq] at h
  change ManySpend.Rpl.B4.B4Prime b.calls (Nr (pageOutBudget b)) 120 * (2 : ℚ) ^ 100 ≤ _ at h
  linarith

/-- Term 4: `term4B3w` linear bound at `pageOutBudget b`. -/
theorem term4B3w_linear_bound (b : HonestCall.Budget) (hc : b.calls ≤ 2 ^ 20) :
    term4B3w (pageOutBudget b) * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 5 * (b.work : ℚ) +
      (1 : ℚ) / 10 ^ 5 * (b.submissions : ℚ) +
      (1527 : ℚ) / 10 ^ 5 * (b.calls : ℚ) := by
  have hbc32 : (pageOutBudget b).calls ≤ 2 ^ 32 := le_trans hc (by norm_num)
  have h := term4_linear_bound (pageOutBudget b) hbc32
  rw [pageOutBudget_sum_eq] at h
  linarith

/-- Term 5: `term5SwapMulti` linear bound at `pageOutBudget b`. -/
theorem term5SwapMulti_linear_bound (b : HonestCall.Budget) (m : Nat)
    (hc : b.calls ≤ 2 ^ 20) (hm : m ≤ 2 ^ 20) :
    term5SwapMulti (pageOutBudget b) m * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 5 * (b.work : ℚ) +
      (1 : ℚ) / 10 ^ 5 * (b.submissions : ℚ) +
      (1527 : ℚ) / 10 ^ 5 * (b.calls : ℚ) := by
  have h := term5Multi_linear_bound (pageOutBudget b) m hc hm
  rw [pageOutBudget_sum_eq] at h
  linarith

/-- Term 6: `term6Eps0` linear bound at `pageOutBudget b` over the whole stated range. -/
theorem term6Eps0_linear_bound (b : HonestCall.Budget) (initLen : Nat)
    (hc : b.calls ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) :
    term6Eps0 (pageOutBudget b) initLen * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 6 * (b.work : ℚ) +
      (1 : ℚ) / 10 ^ 6 * (b.submissions : ℚ) +
      (36 : ℚ) / 100 * (b.calls : ℚ) := by
  unfold term6Eps0 eps0Unrounded ManySpend.Arithmetic.manyPaymentBound
    ManySpend.Arithmetic.localTotal ManySpend.Arithmetic.keyTerm ManySpend.Arithmetic.progTerm
    footprintVal bndVal pageOutBudget
  dsimp only [PTOP.R2L.Fix32Core.pubFinishQueriesCore]
  rw [ManySpend.SimFresh.epsPProved_eq, ManySpend.SimCons.epsCProved_eq,
      ManySpend.Capacity.providerReadCap_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hinitU : (initLen : ℚ) ≤ (2 : ℚ) ^ 32 := by exact_mod_cast hinit
  have hcm1 : ((b.calls - 1 : Nat) : ℚ) ≤ (b.calls : ℚ) := by
    exact_mod_cast Nat.sub_le b.calls 1
  set w : ℚ := (b.work : ℚ)
  set s : ℚ := (b.submissions : ℚ)
  set c : ℚ := (b.calls : ℚ)
  have hcast1 : ((b.work + 1526 * b.calls + b.submissions * 1111 + 0 * 0 + b.calls * 28423216 : Nat) : ℚ) =
      w + 1111 * s + 28424742 * c := by dsimp [w, s, c]; push_cast; ring
  have hcast2 : ((b.work + 1526 * b.calls + b.submissions * 1111 + 0 * 0 + b.calls * 28423216 +
      b.calls * 1437 + 1 : Nat) : ℚ) =
      w + 1111 * s + 28426179 * c + 1 := by dsimp [w, s, c]; push_cast; ring
  have hcast3 : ((2 * (b.calls - 1) * 8 * 8 + 2 * 8 * initLen : Nat) : ℚ) =
      128 * ((b.calls - 1 : Nat) : ℚ) + 16 * (initLen : ℚ) := by push_cast; ring
  rw [hcast1, hcast2, hcast3]
  have hc2 : c * c ≤ (2 : ℚ) ^ 20 * c := mul_le_mul hcU (le_refl c) hc0 (by positivity)
  have hc3 : c * c * c ≤ (2 : ℚ) ^ 40 * c := by
    have := mul_le_mul hc2 hcU hc0 (by positivity)
    linarith
  have hc_w : c * w ≤ (2 : ℚ) ^ 20 * w := mul_le_mul hcU (le_refl w) hw0 (by positivity)
  have hc_s : c * s ≤ (2 : ℚ) ^ 20 * s := mul_le_mul hcU (le_refl s) hs0 (by positivity)
  have hw_c : w * c ≤ (2 : ℚ) ^ 20 * w := by linarith
  have hs_c : s * c ≤ (2 : ℚ) ^ 20 * s := by linarith
  have hc2_w : c * c * w ≤ (2 : ℚ) ^ 40 * w := by
    have := mul_le_mul hc2 (le_refl w) hw0 (by positivity)
    linarith
  have hc2_s : c * c * s ≤ (2 : ℚ) ^ 40 * s := by
    have := mul_le_mul hc2 (le_refl s) hs0 (by positivity)
    linarith
  have hc_cm1 : c * ((b.calls - 1 : Nat) : ℚ) ≤ (2 : ℚ) ^ 20 * c :=
    mul_le_mul hcU hcm1 (Nat.cast_nonneg _) (by positivity)
  have hc_init : c * (initLen : ℚ) ≤ c * (2 : ℚ) ^ 32 :=
    mul_le_mul (le_refl c) hinitU (Nat.cast_nonneg _) hc0
  linarith

/-- Term 7: `7 * calls * capMax` linear bound. -/
theorem seven_calls_capMax_linear_bound (b : HonestCall.Budget) :
    ((7 * b.calls : Nat) : ℚ) * capMax * (2 : ℚ) ^ 100 ≤
      (198254 : ℚ) / 10 ^ 6 * (b.calls : ℚ) := by
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have hcap : capMax ≤ 9063 / (10000 * (2 : ℚ) ^ 105) := AspisNumeric.capMax_le_tight
  have hcap100 : capMax * (2 : ℚ) ^ 100 ≤ 9063 / 320000 := by
    have := mul_le_mul_of_nonneg_right hcap (le_of_lt hpow)
    linarith
  push_cast
  nlinarith

/-- Term 8: `walletRareEventBound` linear bound over the whole stated range. -/
theorem walletRareEventBound_linear_bound (b : HonestCall.Budget)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) :
    walletRareEventBound b * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 6 * (b.work : ℚ) +
      (265 : ℚ) / 10 ^ 6 * (b.submissions : ℚ) +
      (605 : ℚ) / 10 ^ 6 * (b.calls : ℚ) := by
  unfold walletRareEventBound realNtot realNsq pageOutBudget BinCombinedMerkleCollision.kappa
  dsimp only [PTOP.R2L.Fix32Core.pubFinishQueriesCore]
  rw [ManySpend.Capacity.providerReadCap_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have hwU : (b.work : ℚ) + 1526 * (b.calls : ℚ) ≤ (2 : ℚ) ^ 100 := by
    have hq : ((b.work + 1526 * b.calls : Nat) : ℚ) ≤ ((2 ^ 100 : Nat) : ℚ) := by exact_mod_cast hw
    push_cast at hq
    exact hq
  have hsU : (b.submissions : ℚ) ≤ (2 : ℚ) ^ 100 := by exact_mod_cast hs
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hsqCap : AspisRRRustMass.providerSqueezeCap ≤ 1000 := by
    unfold AspisRRRustMass.providerSqueezeCap; decide
  have hnt : ((b.work + 1526 * b.calls + b.calls * 28423216 + b.submissions * 1111 : Nat) : ℚ) =
      (b.work : ℚ) + 28424742 * (b.calls : ℚ) + 1111 * (b.submissions : ℚ) := by
    push_cast; ring
  have hns : ((b.work + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap +
      b.submissions * 1111 : Nat) : ℚ) ≤
      (b.work : ℚ) + 2526 * (b.calls : ℚ) + 1111 * (b.submissions : ℚ) := by
    have hnat : b.work + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap +
        b.submissions * 1111 ≤ b.work + 2526 * b.calls + 1111 * b.submissions := by
      have := Nat.mul_le_mul_left b.calls hsqCap; omega
    have hq : ((b.work + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap +
        b.submissions * 1111 : Nat) : ℚ) ≤
        ((b.work + 2526 * b.calls + 1111 * b.submissions : Nat) : ℚ) := by exact_mod_cast hnat
    have hq' : ((b.work + 2526 * b.calls + 1111 * b.submissions : Nat) : ℚ) =
        (b.work : ℚ) + 2526 * (b.calls : ℚ) + 1111 * (b.submissions : ℚ) := by push_cast; ring
    linarith
  rw [hnt]
  set Ntot : ℚ := (b.work : ℚ) + 28424742 * (b.calls : ℚ) + 1111 * (b.submissions : ℚ)
  have hNtot_nn : (0 : ℚ) ≤ Ntot := by dsimp [Ntot]; linarith
  have hNtot_U : Ntot ≤ 1113 * (2 : ℚ) ^ 100 := by dsimp [Ntot]; linarith
  have hNtot2 : Ntot ^ 2 ≤ (1113 * (2 : ℚ) ^ 100) * Ntot := by nlinarith
  have hcirc : circleCeiling ≤ 1 / (2 : ℚ) ^ 123 := by norm_num [circleCeiling_eq]
  have hcirc_mul :
      ((b.work + 1526 * b.calls + b.calls * AspisRRRustMass.providerSqueezeCap +
        b.submissions * 1111 : Nat) : ℚ) * (2 * circleCeiling) ≤
      ((b.work : ℚ) + 2526 * (b.calls : ℚ) + 1111 * (b.submissions : ℚ)) * (2 / (2 : ℚ) ^ 123) := by
    have hnn : (0 : ℚ) ≤ 2 * circleCeiling := by linarith [circleCeiling_nonneg]
    have h1 := mul_le_mul_of_nonneg_right hns hnn
    have h2 := mul_le_mul_of_nonneg_left
      (show 2 * circleCeiling ≤ 2 / (2 : ℚ) ^ 123 by linarith)
      (by linarith : (0 : ℚ) ≤ (b.work : ℚ) + 2526 * (b.calls : ℚ) + 1111 * (b.submissions : ℚ))
    linarith
  have hcirc_mul100 := mul_le_mul_of_nonneg_right hcirc_mul (le_of_lt hpow)
  rw [add_mul]
  dsimp [Ntot] at hNtot2
  linarith

/-- Terms 9 & 10: `1 / 2^126 + calls / 2^190` linear bound. -/
theorem const_and_calls190_linear_bound (b : HonestCall.Budget) (hc1 : 1 ≤ b.calls) :
    (1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190) * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 6 * (b.calls : ℚ) := by
  have hc_ge1 : (1 : ℚ) ≤ (b.calls : ℚ) := by exact_mod_cast hc1
  linarith

/-- Term 11: `calls * KpolePageOut` linear bound over the whole stated range. -/
theorem calls_KpolePageOut_linear_bound (b : HonestCall.Budget) (hc : b.calls ≤ 2 ^ 20) :
    ((b.calls : ℚ) * KpolePageOut b) * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 10 * (b.work : ℚ) +
      (1 : ℚ) / 10 ^ 10 * (b.submissions : ℚ) +
      (3907 : ℚ) / 10 ^ 6 * (b.calls : ℚ) := by
  rw [KpolePageOut_eq]
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hcw : (b.calls : ℚ) * (b.work : ℚ) ≤ (2 : ℚ) ^ 20 * (b.work : ℚ) :=
    mul_le_mul hcU (le_refl _) hw0 (by positivity)
  have hcs : (b.calls : ℚ) * (b.submissions : ℚ) ≤ (2 : ℚ) ^ 20 * (b.submissions : ℚ) :=
    mul_le_mul hcU (le_refl _) hs0 (by positivity)
  have hcc : (b.calls : ℚ) * (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 * (b.calls : ℚ) :=
    mul_le_mul hcU (le_refl _) hc0 (by positivity)
  linarith

/-- Term 12: `pageKeyHopBoundPageOut` linear bound over the whole stated range. -/
theorem pageKeyHopBoundPageOut_linear_bound (b : HonestCall.Budget) (hc : b.calls ≤ 2 ^ 20) :
    pageKeyHopBoundPageOut b * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 10 * (b.work : ℚ) +
      (1 : ℚ) / 10 ^ 10 * (b.submissions : ℚ) +
      (1 : ℚ) / 10 ^ 10 * (b.calls : ℚ) := by
  rw [pageKeyHopBoundPageOut_eq]
  unfold realNtotPageOut
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hch : (Nat.choose (8 * b.calls) 2 : ℚ) ≤ 64 * (b.calls : ℚ) * (b.calls : ℚ) := by
    have hle : Nat.choose (8 * b.calls) 2 ≤ (8 * b.calls) * (8 * b.calls) := by
      rw [Nat.choose_two_right]
      exact le_trans (Nat.div_le_self _ 2) (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
    have hq : ((Nat.choose (8 * b.calls) 2 : Nat) : ℚ) ≤
        (((8 * b.calls) * (8 * b.calls) : Nat) : ℚ) := by exact_mod_cast hle
    push_cast at hq
    linarith
  have hwc : (b.work : ℚ) * (b.calls : ℚ) ≤ (b.work : ℚ) * (2 : ℚ) ^ 20 :=
    mul_le_mul_of_nonneg_left hcU hw0
  have hsc : (b.submissions : ℚ) * (b.calls : ℚ) ≤ (b.submissions : ℚ) * (2 : ℚ) ^ 20 :=
    mul_le_mul_of_nonneg_left hcU hs0
  have hcc : (b.calls : ℚ) * (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 * (b.calls : ℚ) :=
    mul_le_mul hcU (le_refl _) hc0 (by positivity)
  push_cast
  linarith

/-- Term 13: `pageStoreFreshBound` linear bound over the whole stated range. -/
theorem pageStoreFreshBound_linear_bound (b : HonestCall.Budget) (seenCard : Nat)
    (hc : b.calls ≤ 2 ^ 20) (hseen : seenCard ≤ 2 ^ 80) :
    pageStoreFreshBound b seenCard * (2 : ℚ) ^ 100 ≤
      (7813 : ℚ) / 10 ^ 6 * (b.calls : ℚ) := by
  unfold pageStoreFreshBound
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hcU : (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 := by exact_mod_cast hc
  have hseenU : (seenCard : ℚ) ≤ (2 : ℚ) ^ 80 := by exact_mod_cast hseen
  have hcc : (b.calls : ℚ) * (b.calls : ℚ) ≤ (2 : ℚ) ^ 20 * (b.calls : ℚ) :=
    mul_le_mul hcU (le_refl _) hc0 (by positivity)
  have hcs : 8 * (b.calls : ℚ) * (seenCard : ℚ) ≤ 8 * (b.calls : ℚ) * (2 : ℚ) ^ 80 :=
    mul_le_mul_of_nonneg_left hseenU (by positivity)
  have h56 : 56 * (b.calls : ℚ) * (b.calls : ℚ) ≤ 56 * (2 : ℚ) ^ 20 * (b.calls : ℚ) := by
    rw [mul_assoc]
    linarith [mul_le_mul_of_nonneg_left hcc (by norm_num : (0 : ℚ) ≤ 56)]
  push_cast
  linarith

/-- Term 14: `pageNonZeroExtra` linear bound. -/
theorem pageNonZeroExtra_linear_bound (b : HonestCall.Budget) :
    pageNonZeroExtra b.calls * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 10 * (b.calls : ℚ) := by
  unfold pageNonZeroExtra
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  linarith

/-- Term 15: `35 * calls * capMax * pfMass` linear bound over the whole stated range. -/
theorem pfMass_summand_linear_bound (b : HonestCall.Budget)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc : b.calls ≤ 2 ^ 20) :
    (((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass (pageOutBudget b)) * (2 : ℚ) ^ 100 ≤
      (1 : ℚ) / 10 ^ 10 * (b.calls : ℚ) := by
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have hcap : capMax ≤ 9063 / (10000 * (2 : ℚ) ^ 105) := AspisNumeric.capMax_le_tight
  have hpf52 : AspisRR.PfMass.pfMass (pageOutBudget b) ≤ 1 / (2 : ℚ) ^ 52 :=
    pfMass_pageOutBudget_le_two_pow_neg52 b hw hs hc
  have h35 : (35 * (b.calls : ℚ) * capMax) * (2 : ℚ) ^ 100 ≤ (b.calls : ℚ) := by
    have h1 : capMax * (2 : ℚ) ^ 100 ≤ 9063 / (10000 * 32) := by
      have := mul_le_mul_of_nonneg_right hcap (le_of_lt hpow)
      linarith
    nlinarith
  have h35_nn : (0 : ℚ) ≤ ((35 * b.calls : Nat) : ℚ) * capMax * (2 : ℚ) ^ 100 :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) capMax_nonneg) (le_of_lt hpow)
  have hmul := mul_le_mul_of_nonneg_left hpf52 h35_nn
  push_cast at hmul ⊢
  nlinarith

/-- Explicit linear bound over the whole stated range:
`walletTotalError7 b m initLen seenCard ≤ (0.028555 * work + 0.301858 * submissions + 0.950113 * calls) / 2^100`. -/
theorem walletTotalError7_linear_bound (b : HonestCall.Budget) (m initLen seenCard : Nat)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc1 : 1 ≤ b.calls) (hc : b.calls ≤ 2 ^ 20)
    (hm : m ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) (hseen : seenCard ≤ 2 ^ 80) :
    walletTotalError7 b m initLen seenCard ≤
      ((28555 : ℚ) / 10 ^ 6 * (b.work : ℚ) +
       (301858 : ℚ) / 10 ^ 6 * (b.submissions : ℚ) +
       (950113 : ℚ) / 10 ^ 6 * (b.calls : ℚ)) / (2 : ℚ) ^ 100 := by
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  have h1 := Klevel_linear_bound b hw hs hc1 hc
  have h2 := term2RootMulti_linear_bound b m hw hs hc hm
  have h3 := B4Prime_linear_bound b hc
  have h4 := term4B3w_linear_bound b hc
  have h5 := term5SwapMulti_linear_bound b m hc hm
  have h6 := term6Eps0_linear_bound b initLen hc hinit
  have h7 := seven_calls_capMax_linear_bound b
  have h8 := walletRareEventBound_linear_bound b hw hs hc
  have h9 := const_and_calls190_linear_bound b hc1
  have h11 := calls_KpolePageOut_linear_bound b hc
  have h12 := pageKeyHopBoundPageOut_linear_bound b hc
  have h13 := pageStoreFreshBound_linear_bound b seenCard hc hseen
  have h14 := pageNonZeroExtra_linear_bound b
  have h15 := pfMass_summand_linear_bound b hw hs hc
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hpow]
  unfold walletTotalError7 walletExplicitError7 walletExplicitError B_pageout2_base
  set b' := pageOutBudget b
  change (Klevel b.work b.calls (b'.work + 1252 * b.calls + 1111 * b.submissions) b.submissions +
    term2RootMulti b' m + ManySpend.Rpl.B4.B4Prime b.calls (Nr b') 120 +
    term4B3w b' + term5SwapMulti b' m + term6Eps0 b' initLen +
    ((7 * b.calls : Nat) : ℚ) * capMax + walletRareEventBound b +
    1 / (2 : ℚ) ^ 126 + (b.calls : ℚ) / (2 : ℚ) ^ 190 + (b.calls : ℚ) * KpolePageOut b +
    pageKeyHopBoundPageOut b + pageStoreFreshBound b seenCard + pageNonZeroExtra b.calls +
    ((35 * b.calls : Nat) : ℚ) * capMax * AspisRR.PfMass.pfMass b') * (2 : ℚ) ^ 100 ≤
    (28555 : ℚ) / 10 ^ 6 * (b.work : ℚ) +
    (301858 : ℚ) / 10 ^ 6 * (b.submissions : ℚ) +
    (950113 : ℚ) / 10 ^ 6 * (b.calls : ℚ)
  linarith

/-- Contract-shape corollary over the whole stated range:
`walletTotalError7 b m initLen seenCard ≤ (b.work + b.submissions + b.calls) / 2^100`. -/
theorem walletTotalError7_contract_shape (b : HonestCall.Budget) (m initLen seenCard : Nat)
    (hw : b.work + 1526 * b.calls ≤ 2 ^ 100) (hs : b.submissions ≤ 2 ^ 100)
    (hc1 : 1 ≤ b.calls) (hc : b.calls ≤ 2 ^ 20)
    (hm : m ≤ 2 ^ 20) (hinit : initLen ≤ 2 ^ 32) (hseen : seenCard ≤ 2 ^ 80) :
    walletTotalError7 b m initLen seenCard ≤
      ((b.work : ℚ) + (b.submissions : ℚ) + (b.calls : ℚ)) / (2 : ℚ) ^ 100 := by
  have hlin := walletTotalError7_linear_bound b m initLen seenCard hw hs hc1 hc hm hinit hseen
  have hw0 : (0 : ℚ) ≤ (b.work : ℚ) := Nat.cast_nonneg _
  have hs0 : (0 : ℚ) ≤ (b.submissions : ℚ) := Nat.cast_nonneg _
  have hc0 : (0 : ℚ) ≤ (b.calls : ℚ) := Nat.cast_nonneg _
  have hpow : (0 : ℚ) < (2 : ℚ) ^ 100 := by positivity
  refine le_trans hlin ?_
  apply div_le_div_of_nonneg_right _ (le_of_lt hpow)
  linarith

end AspisRRPageOut3ContractShape

#check @AspisRRPageOut3ContractShape.walletTotalError7_linear_bound
#check @AspisRRPageOut3ContractShape.walletTotalError7_contract_shape

#print axioms AspisRRPageOut3ContractShape.walletTotalError7_linear_bound
#print axioms AspisRRPageOut3ContractShape.walletTotalError7_contract_shape
