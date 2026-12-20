import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Arithmetic at the original component ceilings. No giant retry power
is evaluated. The threshold is a boundary for the analysis only. -/
set_option autoImplicit false
namespace AspisE2E.F2Average

def threshold : Nat := 2^109

theorem threshold_parameters :
    0 < threshold.choose 2 ∧
    (2147483647 : ℚ)^7 * (19/50) ≤ (threshold.choose 2 : ℚ) * (1-19/50)^2 ∧
    (3/8 : ℚ) ≤ 19/50 - 2 * (threshold.choose 2 : ℚ) / (((2^31-1 : ℕ)^8 : ℕ) : ℚ) := by
  rw [Nat.choose_two_right]
  norm_num [threshold]

theorem threshold_residual (w : ℚ) (hw : 0 ≤ w) (hu : w ≤ 2^21) (n : Nat)
    (hn : 240 ≤ n) :
    w * (1/2 : ℚ)^n ≤ 1/2^219 := by
  have h := pow_le_pow_of_le_one (by norm_num : (0:ℚ) ≤ 1/2) (by norm_num) hn
  exact (mul_le_mul hu h (by positivity) (by positivity)).trans (by norm_num)

theorem component_budget (Q P E H U : Nat)
    (heq : Q = P + 8000 * E + H)
    (hp : P ≤ 2^112) (he : E ≤ 2^20) (hh : H ≤ 2^112) (hu : U ≤ 2^32) :
    let N : ℚ := (((2^31-1 : ℕ)^8 : ℕ) : ℚ)
    U * (((Q : ℚ) + 1) / N) + 8/3 * (3 * ((Q : ℚ)^2 / (2*N))) + 1/2^219 ≤
      (((Q : ℚ)+1)/2^115 + 3*(Q : ℚ)/2^34)/2^100 := by
  intro N
  have hq : (Q : ℚ) ≤ 2^113 + 2^33 := by
    exact_mod_cast (show Q ≤ 2^113 + 2^33 by omega)
  have hu' : (U : ℚ) ≤ 2^32 := by exact_mod_cast hu
  have a := mul_le_mul_of_nonneg_right hu' (by positivity : (0:ℚ) ≤ Q + 1)
  have b := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg Q)
  norm_num [N]
  linarith only [a,b,Nat.cast_nonneg (α := ℚ) Q]

#print axioms threshold_parameters
#print axioms threshold_residual
#print axioms component_budget
end AspisE2E.F2Average
