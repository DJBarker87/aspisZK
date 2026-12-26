import Scan10

noncomputable section
namespace V2.Coupling.R3.Count
open Sound Sound.RO
set_option autoImplicit false
set_option maxHeartbeats 300000

-- Each orbit occurs at most once in a basis vector. After exposing
-- four nodes, at most six other query nodes occur in each such vector.
theorem dimensions :
    22 * 10 + 15 ≤ 256 ∧
    22 * (6 + 5) + 4 + 10 ≤ 256 ∧
    21 * 10 = 210 ∧ 21 * 6 = 126 ∧
    Nat.choose 21 4 = 171 * Nat.choose 7 4 ∧ Nat.choose 126 3 = 325500 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : 4 ≤ 21),
      Nat.choose_eq_factorial_div_factorial (by decide : 4 ≤ 7),
      Nat.choose_eq_factorial_div_factorial (by decide : 3 ≤ 126)]
  decide

def mixedFactor : ℚ :=
  60 * 210 * 21 / 2097152 +
  3 * 420 * (21 * 21 / 2097152 + 7875 * (21 / (2097152-1))^2 +
    171 * 325500 * (17 / (2097152-6))^3)

def mixed : ℝ := ((mixedFactor * accepted : ℚ) : ℝ)

theorem mixedNumeric : (2:ℝ)^20 * 8 * mixed < (1/10) / 2^130 := by
  have upper := circle_rounding
  unfold Sound.base at upper
  have h : (2:ℚ)^20 * 8 * (mixedFactor * accepted) < (1/10)/2^130 := by
    unfold mixedFactor
    linarith only [upper]
  unfold mixed
  have q := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at q ⊢
  exact q

theorem combinedNumeric : (2:ℝ)^20 * 8 * (single + mixed) < (3/4) / 2^130 := by
  have h : (2:ℝ)^20 * 8 * single < (65/100)/2^130 := by
    unfold single
    rw [show Nat.choose 21 11 = 352716 by rw [Nat.choose_eq_factorial_div_factorial (by decide)]; rfl]
    norm_num [Nat.factorial]
  linarith only [h,mixedNumeric]

#print axioms dimensions
#print axioms mixedNumeric
#print axioms combinedNumeric
end V2.Coupling.R3.Count
