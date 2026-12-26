import redirect3.Secure
import redirect3.D1
import model4.WorkBounds

noncomputable section
namespace V2Model.Redirect3
open V2.Redirect2 V2.Cost2.Security
set_option autoImplicit false
set_option exponentiation.threshold 512

local notation "H" => (2^20 : ℕ)
local notation "Q" => (2^96 : ℕ)
local notation "U" => (2^64 : ℕ)
local notation "T" => (Q + U)

theorem count (m t : ℕ) (le : m ≤ t) :
    FG.Capacity.exclusions m (t-m) = 2*m*t+1 := by
  have e := Nat.sub_add_cancel le
  unfold FG.Capacity.exclusions
  calc
    _ = 2*m*(t-m+m)+1 := by ring
    _ = _ := by rw [e]

theorem key96 :
    T+6 < 2^128 ∧
    (1 : ℝ)/2^6 < keyCost (3*H) H H T 4 ∧ keyCost (3*H) H H T 4 < (1 : ℝ)/2^5 ∧
    (1 : ℝ)/2^67 < keyCost (6*H) H H T 6 ∧ keyCost (6*H) H H T 6 < (1 : ℝ)/2^66 := by
  unfold keyCost
  rw [count _ _ (by norm_num),count _ _ (by norm_num)]
  norm_num [V2.Sound.p]

/-- With a budget of 2^102 and the same auxiliary allowance, the offset
key term already exceeds one. -/
theorem offsetCap :
    1 < keyCost (3*H) H H (2^102+U) 4 := by
  unfold keyCost
  rw [count _ _ (by norm_num)]
  norm_num [V2.Sound.p]

private theorem collision96 (c : ℕ) (e : c = 4 ∨ c = 6) :
    (crBound (T+4) : ℝ) < (1 : ℝ)/2^117 ∧
    (saltCRBound (T+c) : ℝ) < (1 : ℝ)/2^115 := by
  have a : crBound (T+4) < (1 : ℚ)/2^117 := by
    rw [crBound,ite_eq_left (by norm_num [pM]),Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  have b : saltCRBound (T+c) < (1 : ℚ)/2^115 := by
    rcases e with rfl|rfl <;>
      rw [saltCRBound,ite_eq_left (by norm_num [pM]),Nat.choose_two_right] <;>
      exact (min_le_right _ _).trans_lt (by norm_num [pM])
  constructor
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a
  · simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b

/-- The commitment curve is an explicit input, including for D1. -/
theorem joint96 (curve : ℕ → ℚ) (cm : (curve (T+6) : ℝ) < (1 : ℝ)/2^115) :
    fullBound H Q U 4 (keyCost (3*H) H H T 4) curve < (1 : ℝ) / 2^5 ∧
    fullBound H Q U 6 (keyCost (6*H) H H T 6) curve < (1 : ℝ) / 2^36 := by
  have pin : keyCost (3*H) H H T 4 < (1 : ℝ)/40 := by
    unfold keyCost
    rw [count _ _ (by norm_num)]
    norm_num [V2.Sound.p]
  have a := collision96 4 (.inl rfl)
  have b := collision96 6 (.inr rfl)
  constructor
  · exact (min_le_right _ _).trans_lt
      ((add_lt_add (add_lt_add (add_lt_add (add_lt_add Work.error96.2 pin) a.1) a.2) cm).trans
        (by norm_num))
  · exact (min_le_right _ _).trans_lt
      ((add_lt_add (add_lt_add (add_lt_add (add_lt_add Work.error96.2 key96.2.2.2.2) b.1) b.2) cm).trans
        (by norm_num))

local notation "UD" => uDerived
local notation "TD" => (Q + UD)

/-- Exact bit-width enclosure of the derived auxiliary primitive budget `uDerived = 3,229,614,080`
(`uDerived = 385 * 2^23`, giving `31.5882 < 537/17 < log2(uDerived) < 1232/39 < 31.5898 < 31.6`)
and tabulated `findOpening` ceiling `12,582,912 = 3 * 2^22` (`23.583 < 283/12 < log2 < 401/17 < 23.589`). -/
theorem derivedBudgetBits :
    uDerived = 3229614080 ∧
    uDerived = 385 * 2 ^ 23 ∧
    2 ^ 146 < (385 : ℕ) ^ 17 ∧ (385 : ℕ) ^ 39 < 2 ^ 335 ∧
    (385 : ℕ) ^ 10 < 2 ^ 86 ∧
    3 * (H + 3 * H) = 12582912 ∧
    3 * (H + 3 * H) = 3 * 2 ^ 22 ∧
    2 ^ 19 < (3 : ℕ) ^ 12 ∧ (3 : ℕ) ^ 17 < 2 ^ 27 := by
  refine ⟨uDerived_eq, ?_, by norm_num, by norm_num, by norm_num, by decide, by decide,
    by norm_num, by norm_num⟩
  rw [uDerived_eq]
  decide

theorem key96Derived :
    TD + 6 < 2^128 ∧
    (1 : ℝ)/2^6 < keyCost (3*H) H H TD 4 ∧ keyCost (3*H) H H TD 4 < (1 : ℝ)/2^5 ∧
    (1 : ℝ)/2^67 < keyCost (6*H) H H TD 6 ∧ keyCost (6*H) H H TD 6 < (1 : ℝ)/2^66 := by
  unfold keyCost
  rw [uDerived_eq, count _ _ (by norm_num), count _ _ (by norm_num)]
  norm_num [V2.Sound.p]

private theorem collision96Derived (c : ℕ) (e : c = 4 ∨ c = 6) :
    (crBound (TD + 4) : ℝ) < (1 : ℝ)/2^117 ∧
    (saltCRBound (TD + c) : ℝ) < (1 : ℝ)/2^115 := by
  have a : crBound (TD + 4) < (1 : ℚ)/2^117 := by
    rw [uDerived_eq, crBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right]
    exact (min_le_right _ _).trans_lt (by norm_num [pM])
  have b : saltCRBound (TD + c) < (1 : ℚ)/2^115 := by
    rcases e with rfl | rfl <;>
      rw [uDerived_eq, saltCRBound, ite_eq_left (by norm_num [pM]), Nat.choose_two_right] <;>
      exact (min_le_right _ _).trans_lt (by norm_num [pM])
  constructor
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr a
  · simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr b

theorem joint96Derived (curve : ℕ → ℚ) (cm : (curve (TD + 6) : ℝ) < (1 : ℝ)/2^115) :
    fullBound H Q UD 4 (keyCost (3*H) H H TD 4) curve < (1 : ℝ) / 2^5 ∧
    fullBound H Q UD 6 (keyCost (6*H) H H TD 6) curve < (1 : ℝ) / 2^36 := by
  have pin : keyCost (3*H) H H TD 4 < (1 : ℝ)/40 := by
    unfold keyCost
    rw [uDerived_eq, count _ _ (by norm_num)]
    norm_num [V2.Sound.p]
  have a := collision96Derived 4 (.inl rfl)
  have b := collision96Derived 6 (.inr rfl)
  constructor
  · exact (min_le_right _ _).trans_lt
      ((add_lt_add (add_lt_add (add_lt_add (add_lt_add Work.error96.2 pin) a.1) a.2) cm).trans
        (by norm_num))
  · exact (min_le_right _ _).trans_lt
      ((add_lt_add (add_lt_add (add_lt_add (add_lt_add Work.error96.2 key96Derived.2.2.2.2) b.1) b.2) cm).trans
        (by norm_num))

#print axioms count
#print axioms key96
#print axioms offsetCap
#print axioms joint96
#print axioms derivedBudgetBits
#print axioms key96Derived
#print axioms joint96Derived
end V2Model.Redirect3
