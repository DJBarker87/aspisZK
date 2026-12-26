import Rank5.Privacy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace V2Model.B3.Rank
open Real
set_option autoImplicit false

/-- Factor out 130 whole bits. The remaining comparisons use two
integer powers of exponent 200 and a shift by at most 49 bits. -/
private theorem interval (x : ℝ) (lo : 620900/10^45 < x) (hi : x < 620901/10^45) :
    26047/200 < -log x / log 2 ∧ -log x / log 2 < 26049/200 := by
  have lower : (10^45 : ℕ)^200 < (620900 * 2^130)^200 * 2^49 := by decide +kernel
  have upper : (620901 * 2^130 : ℕ)^200 * 2^47 < (10^45)^200 := by decide +kernel
  have hx : 0 < x := lt_trans (by positivity) lo
  have left : 1 < (x * 2^130)^200 * 2^49 := by
    refine lt_trans ?_ (mul_lt_mul_of_pos_right (pow_lt_pow_left₀
      (mul_lt_mul_of_pos_right lo (by positivity : (0:ℝ) < 2^130))
      (by positivity) (by decide : 200 ≠ 0)) (by positivity))
    rw [div_mul_eq_mul_div, div_pow, div_mul_eq_mul_div, lt_div_iff₀ (by positivity), one_mul]
    exact_mod_cast lower
  have right : (x * 2^130)^200 * 2^47 < 1 := by
    refine lt_trans (mul_lt_mul_of_pos_right (pow_lt_pow_left₀
      (mul_lt_mul_of_pos_right hi (by positivity : (0:ℝ) < 2^130))
      (by positivity) (by decide : 200 ≠ 0)) (by positivity)) ?_
    rw [div_mul_eq_mul_div, div_pow, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast upper
  have a := log_lt_log one_pos left
  have b := log_lt_log (by positivity) right
  simp (disch := positivity) only [log_mul, log_pow, log_one, Nat.cast_ofNat] at a b
  have pos : 0 < log 2 := log_pos (by norm_num)
  rw [lt_div_iff₀ pos, div_lt_iff₀ pos]
  constructor <;> linarith only [a,b]

theorem bits :
    let x := D (2^20) (2^96)
    130.235 < -log x / log 2 ∧ -log x / log 2 < 130.245 := by
  have h := interval _ enclosure.1 enclosure.2.1
  norm_num at h ⊢
  exact h

#print axioms bits
end V2Model.B3.Rank
