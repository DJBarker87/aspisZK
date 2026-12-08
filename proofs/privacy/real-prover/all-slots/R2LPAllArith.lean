import CampOwnArithmetic

/-! Exact rational arithmetic showing that the existing unrounded many-payment bound
(`ManySpend.Arithmetic.manyPaymentBound`) PLUS the `n`-call all-slots pole divergence bound
(`n * (phase/2^186 + 1256/2^159 + 1/2^108 + 1/2^200 + 56/2^190)`) still fits cleanly inside
`((q + k + n + p : Nat) : ℚ) / 2^100` for all `q, k, p`, `1 ≤ n ≤ 2^20`, `L ≤ 2^80`. -/

set_option autoImplicit false

namespace ManySpend.Quick.AllSlots

open ManySpend.CampOwn

/-- Per-call real-to-real divergence envelope (with `Q1 = phase q k n p`, `Q2 = 0`, `epsChk = 0`,
and `8 * (4096 * fibre45 / 2^256) ≤ 1/2^108`). -/
def allSlotsCallExtra (B : ℚ) : ℚ :=
  B / 2^186 + 1256 / 2^159 + 1 / 2^108 + 1 / 2^200 + 56 / 2^190

/-- Exact symbolic envelope combining `ManySpend.CampOwn.bound` with `n * allSlotsCallExtra B`. -/
theorem bound_plus_extra_le (n s B T L W : ℚ)
    (hn0 : 0 ≤ n) (hn : n ≤ 2^20) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hL0 : 0 ≤ L) (hL : L ≤ 2^80)
    (hW : n ≤ W) (hW1 : 1 ≤ W) (hB0 : 0 ≤ B) (hB : B ≤ 56854112 * W)
    (hT0 : 0 ≤ T) (hT : T ≤ 56855550 * W) :
    ManySpend.CampOwn.bound n s B T L + n * allSlotsCallExtra B ≤ W / 2^100 := by
  let p : ℚ := 1 / 2^186 + 107080 / 2^256
  let c : ℚ := 28676024 / 2^256
  have hp : 0 ≤ p := by norm_num [p]
  have hc : 0 ≤ c := by norm_num [c]
  have hW0 : 0 ≤ W := by linarith
  have hscap : s ≤ 2^20 := hs.trans hn
  have hkey : n * s ≤ W * (2^20) := mul_le_mul hW hscap hs0 hW0
  have hinit : n * L ≤ W * (2^80) := mul_le_mul hW hL hL0 hW0
  have hnn : n * n ≤ (2^20 : ℚ) * (2^20) := mul_le_mul hn hn hn0 (by norm_num)
  have ht : T * p + c ≤ W * (56855550 * p + c) := by
    have a := mul_le_mul_of_nonneg_right hT hp
    have b := mul_le_mul_of_nonneg_right hW1 hc
    nlinarith
  have hprog : (n * n) * (T * p + c) ≤ ((2^20 : ℚ) * (2^20)) * (W * (56855550 * p + c)) :=
    mul_le_mul hnn ht (by positivity) (by norm_num)
  have hnB : n * B ≤ (2^20 : ℚ) * (56854112 * W) :=
    mul_le_mul hn hB hB0 (by positivity)
  have localHalf :
      (n * B / 2^186 + (n * B + 1256 * n) / 2^159 + n / 2^108 + n / 2^200 + 56 * n / 2^190) +
      (n * B / 2^186 + 1256 * n / 2^159 + n / 2^108 + n / 2^200 + 56 * n / 2^190) ≤ W / 2^101 := by
    norm_num at hnB ⊢
    linarith
  have numeric : 384 * (2^20 : ℚ) / 2^190 + 96 * (2^80 : ℚ) / 2^190 +
      3 * (2^20) * (2^20) * (56855550 * p + c) ≤ 1 / 2^101 := by
    norm_num [p, c]
  have scaled := mul_le_mul_of_nonneg_left numeric hW0
  have hk := mul_le_mul_of_nonneg_left hkey (show (0 : ℚ) ≤ 384 / 2^190 by norm_num)
  have hi := mul_le_mul_of_nonneg_left hinit (show (0 : ℚ) ≤ 96 / 2^190 by norm_num)
  have hg := mul_le_mul_of_nonneg_left hprog (show (0 : ℚ) ≤ 3 by norm_num)
  have reuseHalf : 384 * n * s / 2^190 + 96 * n * L / 2^190 + 3 * n * n * (T * p + c) ≤ W / 2^101 := by
    nlinarith
  unfold ManySpend.CampOwn.bound allSlotsCallExtra
  linarith

theorem phase_cast_eq (q k n p : Nat) :
    (ManySpend.CampOwn.phase q k n p : ℚ) =
      (q : ℚ) + 1111 * (k : ℚ) + 56846432 * (p : ℚ) + 28423216 * (n : ℚ) := by
  simp only [ManySpend.CampOwn.phase, ManySpend.CampaignBound.bnd,
    ManySpend.Capacity.providerReadCap_eq]
  push_cast
  ring

/-- Main arithmetic theorem: existing unrounded `manyPaymentBound` + `n * allSlotsCallExtra (phase q k n p)`
is still at most `((q + k + n + p : Nat) : ℚ) / 2^100` for `1 ≤ n ≤ 2^20` and `L ≤ 2^80`. -/
theorem arithmetic_allSlots (q k n p L : Nat) (hn1 : 1 ≤ n) (hn : n ≤ 2^20) (hL : L ≤ 2^80) :
    ManySpend.Arithmetic.manyPaymentBound n n PTOP.CallLawPivot.K (L + L)
      (ManySpend.CampOwn.phase q k n p) (ManySpend.CampOwn.phase q k n p) 0
      ManySpend.SimFresh.epsPProved ManySpend.SimCons.epsCProved
      (ManySpend.CampOwn.footprintT 1111 ManySpend.Capacity.providerReadCap p
        (ManySpend.CampOwn.budget ManySpend.Capacity.providerReadCap q k n p)) +
      (n : ℚ) * allSlotsCallExtra (ManySpend.CampOwn.phase q k n p : ℚ) ≤
      ((q + k + n + p : Nat) : ℚ) / 2^100 := by
  rw [ManySpend.CampOwn.exact_bound, phase_cast_eq]
  change ManySpend.CampOwn.bound _ _ _ _ _ + _ ≤ (ManySpend.CampOwn.work q k n p : ℚ) / 2^100
  have hW : (n : ℚ) ≤ ManySpend.CampOwn.work q k n p := by
    exact_mod_cast (show n ≤ ManySpend.CampOwn.work q k n p by unfold ManySpend.CampOwn.work; omega)
  have hW1 : (1 : ℚ) ≤ ManySpend.CampOwn.work q k n p :=
    (by exact_mod_cast hn1 : (1 : ℚ) ≤ n).trans hW
  apply bound_plus_extra_le _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast hn)
    (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1)
    (Nat.cast_nonneg _) (by exact_mod_cast hL) hW hW1 (by positivity)
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p]
  · positivity
  · unfold ManySpend.CampOwn.work; push_cast
    nlinarith [Nat.cast_nonneg (α := ℚ) q, Nat.cast_nonneg (α := ℚ) k,
      Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) p,
      show (1 : ℚ) ≤ n by exact_mod_cast hn1]

#print axioms bound_plus_extra_le
#print axioms arithmetic_allSlots

end ManySpend.Quick.AllSlots
