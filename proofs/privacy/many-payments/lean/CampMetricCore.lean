import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ManySpend.CampMetric
/-- Exact rational expression after specializing the unrounded theorem.
B includes all verifier reads; W is a separate attack-work allowance. -/
def bound (n s B T : ℚ) : ℚ :=
  n*B/2^186 + (n*B+1256*n)/2^159 + n/2^108 + n/2^200 + 56*n/2^190 +
  384*n*s/2^190 + 3*n*n*(T*(1/2^186+107080/2^256)+28676024/2^256)

/-- Symbolic envelope: no recurrence, table, or campaign is evaluated. -/
theorem bound_le (n s B T W : ℚ)
    (hn0 : 0 ≤ n) (hn : n ≤ 2^20) (hs0 : 0 ≤ s) (hs : s ≤ n)
    (hW : n ≤ W) (hW1 : 1 ≤ W) (hB0 : 0 ≤ B) (hB : B ≤ 28427056*W)
    (hT0 : 0 ≤ T) (hT : T ≤ 28429605*W) :
    bound n s B T ≤ W/2^100 := by
  let p : ℚ := 1/2^186 + 107080/2^256
  let c : ℚ := 28676024/2^256
  have hp : 0 ≤ p := by norm_num [p]
  have hc : 0 ≤ c := by norm_num [c]
  have hW0 : 0 ≤ W := by linarith
  have hscap : s ≤ 2^20 := hs.trans hn
  have hkey : n*s ≤ W*(2^20) := mul_le_mul hW hscap hs0 hW0
  have hnn : n*n ≤ (2^20 : ℚ)*(2^20) := mul_le_mul hn hn hn0 (by norm_num)
  have ht : T*p+c ≤ W*(28429605*p+c) := by
    have a := mul_le_mul_of_nonneg_right hT hp
    have b := mul_le_mul_of_nonneg_right hW1 hc
    nlinarith
  have hprog : (n*n)*(T*p+c) ≤ ((2^20 : ℚ)*(2^20))*(W*(28429605*p+c)) :=
    mul_le_mul hnn ht (by positivity) (by norm_num)
  have hnB : n*B ≤ (2^20 : ℚ)*(28427056*W) :=
    mul_le_mul hn hB hB0 (by positivity)
  have localHalf : n*B/2^186 + (n*B+1256*n)/2^159 + n/2^108 + n/2^200 + 56*n/2^190 ≤ W/2^101 := by
    norm_num at hnB ⊢
    linarith
  have numeric : 384*(2^20 : ℚ)/2^190 + 3*(2^20)*(2^20)*(28429605*p+c) ≤ 1/2^101 := by
    norm_num [p,c]
  have scaled := mul_le_mul_of_nonneg_left numeric hW0
  have hk := mul_le_mul_of_nonneg_left hkey (show (0:ℚ) ≤ 384/2^190 by norm_num)
  have hg := mul_le_mul_of_nonneg_left hprog (show (0:ℚ) ≤ 3 by norm_num)
  have reuseHalf : 384*n*s/2^190 + 3*n*n*(T*p+c) ≤ W/2^101 := by nlinarith
  change n*B/2^186 + (n*B+1256*n)/2^159 + n/2^108 + n/2^200 + 56*n/2^190 +
    384*n*s/2^190 + 3*n*n*(T*p+c) ≤ W/2^100
  linarith
end ManySpend.CampMetric
#print axioms ManySpend.CampMetric.bound_le
