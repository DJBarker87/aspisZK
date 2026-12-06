import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ManySpend.CampOwn
/-- Exact rational expression with arbitrary initial nonce-store length `L`
(`initLen = 2 * L` when both real and simulated stores start at `oneWallet`). -/
def bound (n s B T L : ℚ) : ℚ :=
  n*B/2^186 + (n*B+1256*n)/2^159 + n/2^108 + n/2^200 + 56*n/2^190 +
  384*n*s/2^190 + 96*n*L/2^190 + 3*n*n*(T*(1/2^186+107080/2^256)+28676024/2^256)

/-- Symbolic envelope when `L ≤ 2^80`: the initial-store term `96*n*L/2^190` is
absorbed into `W/2^101`, keeping the clean `W/2^100` bound with own-prove work
(`2 * providerReadCap = 56854112`) charged in `W`. -/
theorem bound_le (n s B T L W : ℚ)
    (hn0 : 0 ≤ n) (hn : n ≤ 2^20) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hL0 : 0 ≤ L) (hL : L ≤ 2^80)
    (hW : n ≤ W) (hW1 : 1 ≤ W) (hB0 : 0 ≤ B) (hB : B ≤ 56854112*W)
    (hT0 : 0 ≤ T) (hT : T ≤ 56855550*W) :
    bound n s B T L ≤ W/2^100 := by
  let p : ℚ := 1/2^186 + 107080/2^256
  let c : ℚ := 28676024/2^256
  have hp : 0 ≤ p := by norm_num [p]
  have hc : 0 ≤ c := by norm_num [c]
  have hW0 : 0 ≤ W := by linarith
  have hscap : s ≤ 2^20 := hs.trans hn
  have hkey : n*s ≤ W*(2^20) := mul_le_mul hW hscap hs0 hW0
  have hinit : n*L ≤ W*(2^80) := mul_le_mul hW hL hL0 hW0
  have hnn : n*n ≤ (2^20 : ℚ)*(2^20) := mul_le_mul hn hn hn0 (by norm_num)
  have ht : T*p+c ≤ W*(56855550*p+c) := by
    have a := mul_le_mul_of_nonneg_right hT hp
    have b := mul_le_mul_of_nonneg_right hW1 hc
    nlinarith
  have hprog : (n*n)*(T*p+c) ≤ ((2^20 : ℚ)*(2^20))*(W*(56855550*p+c)) :=
    mul_le_mul hnn ht (by positivity) (by norm_num)
  have hnB : n*B ≤ (2^20 : ℚ)*(56854112*W) :=
    mul_le_mul hn hB hB0 (by positivity)
  have localHalf : n*B/2^186 + (n*B+1256*n)/2^159 + n/2^108 + n/2^200 + 56*n/2^190 ≤ W/2^101 := by
    norm_num at hnB ⊢
    linarith
  have numeric : 384*(2^20 : ℚ)/2^190 + 96*(2^80 : ℚ)/2^190 +
      3*(2^20)*(2^20)*(56855550*p+c) ≤ 1/2^101 := by
    norm_num [p,c]
  have scaled := mul_le_mul_of_nonneg_left numeric hW0
  have hk := mul_le_mul_of_nonneg_left hkey (show (0:ℚ) ≤ 384/2^190 by norm_num)
  have hi := mul_le_mul_of_nonneg_left hinit (show (0:ℚ) ≤ 96/2^190 by norm_num)
  have hg := mul_le_mul_of_nonneg_left hprog (show (0:ℚ) ≤ 3 by norm_num)
  have reuseHalf : 384*n*s/2^190 + 96*n*L/2^190 + 3*n*n*(T*p+c) ≤ W/2^101 := by nlinarith
  change n*B/2^186 + (n*B+1256*n)/2^159 + n/2^108 + n/2^200 + 56*n/2^190 +
    384*n*s/2^190 + 96*n*L/2^190 + 3*n*n*(T*p+c) ≤ W/2^100
  linarith

/-- Unconditional envelope for ANY initial nonce-store length `L`: keeps the
exact extra term `96*n*L/2^190` outside `W/2^100`. -/
theorem bound_le_unbounded (n s B T L W : ℚ)
    (hn0 : 0 ≤ n) (hn : n ≤ 2^20) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hW : n ≤ W) (hW1 : 1 ≤ W) (hB0 : 0 ≤ B) (hB : B ≤ 56854112*W)
    (hT0 : 0 ≤ T) (hT : T ≤ 56855550*W) :
    bound n s B T L ≤ W/2^100 + 96*n*L/2^190 := by
  have h0 := bound_le n s B T 0 W hn0 hn hs0 hs le_rfl (by norm_num) hW hW1 hB0 hB hT0 hT
  unfold bound at h0 ⊢
  linarith

end ManySpend.CampOwn
#print axioms ManySpend.CampOwn.bound_le
#print axioms ManySpend.CampOwn.bound_le_unbounded
