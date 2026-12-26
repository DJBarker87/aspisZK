import Sound.Query
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith

namespace V2.Sound

/-- Each factor in the probability without replacement is at most m/n. -/
theorem choose_bound {m n q : ℕ} (hm : m ≤ n) (hq : q ≤ m) (hn : 0 < n) :
    (m.choose q : ℚ) / n.choose q ≤ ((m : ℚ) / n)^q := by
  have step (i : ℕ) (hi : i ≤ m) : (m-i)*n ≤ m*(n-i) := by
    rw [Nat.sub_mul, Nat.mul_sub]
    rw [mul_comm m i]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hm) _
  have prod (r : ℕ) (hr : r ≤ m) : m.descFactorial r * n^r ≤ m^r * n.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := Nat.mul_le_mul (step r (by omega)) (ih (by omega))
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ', pow_succ']
      convert h using 1 <;> ring
  have h := prod q hq
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc, mul_left_comm (m^q)] at h
  have c := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos q)
  have nq := Nat.choose_pos (hq.trans hm)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast c

def unit133 : ℚ := 1 / 2^133

private theorem ratio (x : ℚ) (hx : 0 ≤ x) (h : x * 64 ≤ 778/1000) :
    x^21 ≤ (659/1000) * unit133 := by
  have b : (x*64)^3 ≤ 471/1000 :=
    (pow_le_pow_left₀ (by positivity) h 3).trans (by norm_num)
  have b' : ((x*64)^3)^3 ≤ 1045/10000 :=
    (pow_le_pow_left₀ (by positivity) b 3).trans (by norm_num)
  have y := mul_le_mul (pow_le_pow_left₀ (by positivity) b' 2) b
    (by positivity) (by positivity)
  have le : (x*64)^21 * 128 ≤ 659/1000 := by
    rw [show 21 = (3*3)*2+3 by decide, pow_add, pow_mul, pow_mul]
    exact (mul_le_mul_of_nonneg_right y (by norm_num : (0:ℚ) ≤ 128)).trans (by norm_num)
  unfold unit133
  rw [mul_one_div, le_div_iff₀ (pow_pos (by norm_num) _),
    show 133 = 6*21+7 by decide, pow_add, pow_mul, ← mul_assoc, ← mul_pow]
  rw [show (2:ℚ)^6 = 64 by norm_num, show (2:ℚ)^7 = 128 by norm_num]
  exact le

theorem query_bound : H ≤ (659/1000) * unit133 := by
  apply (choose_bound (m := 25487) (n := N) (q := 21)
    (by decide) (by decide) (by decide)).trans
  apply ratio _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  unfold N
  norm_num

def base : ℚ := 2^31 - 1
def atom : ℚ := (⌈(2:ℚ)^256 / base^5⌉₊ : ℚ) / 2^256
def accepted : ℚ := atom / (1 - base * atom)

theorem base_lower : 200 ≤ base := by
  have h : (2:ℚ)^8 ≤ 2^31 := pow_le_pow_right₀ (by norm_num) (by decide)
  exact le_sub_iff_add_le.mpr ((by norm_num : (200:ℚ)+1 ≤ 2^8).trans h)

theorem atom_nonneg : 0 ≤ atom :=
  div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

private theorem rounding (B x y : ℚ) (hb : 0 < B) (hx : 0 < x) (hy : 0 < y) :
    (⌈B / x⌉₊ : ℚ) / B * y ≤ y/x + y/B := by
  apply le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.ceil_lt_add_one (div_nonneg hb.le hx.le)).le hb.le) hy.le)
  rw [add_div, div_right_comm, div_self hb.ne', add_mul, one_div, one_div,
    inv_mul_eq_div, inv_mul_eq_div]

theorem atom_scaled : atom * 2^155 ≤ 21/20 := by
  have hx : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have hy : (2:ℚ)^31 / base ≤ 201/200 := by
    rw [div_le_iff₀ hx, show (2:ℚ)^31 = base+1 by exact (sub_add_cancel _ _).symm]
    linarith only [base_lower]
  have h1 : (2:ℚ)^155 / base^5 ≤ (201/200)^5 := by
    rw [show 155 = 31*5 by decide, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (pow_nonneg (by norm_num) _) hx.le) hy _
  have h2 : (2:ℚ)^155 / 2^256 ≤ 1 / 2^7 := by
    rw [show 256 = 155+101 by decide, pow_add, ← div_div,
      div_self (pow_pos (by norm_num : (0:ℚ) < 2) 155).ne']
    exact one_div_le_one_div_of_le (by norm_num) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact (rounding _ _ _ (pow_pos (by norm_num) _) (pow_pos hx _) (pow_pos (by norm_num) _)).trans
    ((add_le_add h1 h2).trans (by norm_num))

theorem small_atom : atom * 2^70 ≤ 1 := by
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by decide : 71 ≤ 155)) atom_nonneg
  rw [show 71 = 70+1 by decide, pow_succ, ← mul_assoc] at h
  exact (mul_le_mul_iff_left₀ (by norm_num : (0:ℚ) < 2)).mp
    ((h.trans atom_scaled).trans (by norm_num))

theorem accepted_bound : 0 ≤ accepted ∧ accepted ≤ 2 * atom := by
  have hm : base ≤ (2:ℚ)^69 :=
    (sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ (by norm_num) (by decide : 31 ≤ 69))
  have h := mul_le_mul_of_nonneg_left hm atom_nonneg
  have sm := small_atom
  rw [show 70 = 69+1 by decide, pow_succ, ← mul_assoc] at sm
  have he : 1/2 ≤ 1 - base * atom := by
    have ht := (le_div_iff₀ (by norm_num : (0:ℚ) < 2)).mpr sm
    have hb : base * atom ≤ 1/2 := (mul_comm _ _).le.trans (h.trans ht)
    linarith only [hb]
  refine ⟨div_nonneg atom_nonneg ((by norm_num : (0:ℚ) ≤ 1/2).trans he), ?_⟩
  exact (div_le_div_of_nonneg_left atom_nonneg (by norm_num) he).trans_eq (by ring)

theorem cap_bound (k : ℕ) (hk : k ≤ 1000^6) : (k:ℚ) ≤ 2^60 := by
  rw [show 60 = 10*6 by decide, pow_mul]
  exact_mod_cast hk.trans (Nat.pow_le_pow_left (by decide : 1000 ≤ 2^10) 6)

theorem other_scaled : 152010 * atom ≤ (4/100) * unit133 := by
  have h := atom_scaled
  rw [show 155 = 133+22 by decide, pow_add, ← mul_assoc] at h
  unfold unit133
  rw [mul_one_div, le_div_iff₀ (pow_pos (by norm_num) _), mul_assoc]
  generalize atom * 2^133 = y at *
  linarith only [h]

theorem unit_pos : 0 < unit133 := one_div_pos.mpr (pow_pos (by norm_num) _)

/-- Compare 659/1000 with 2^(-3/5) and 7/10 with 2^(-1/2)
after dividing out the common factor 2^(-133). -/
theorem fractions :
    (659/1000 : ℚ)^5 < 1/2^3 ∧ (7/10 : ℚ)^2 < 1/2 := by
  constructor <;> norm_num

#print axioms other_scaled
#print axioms fractions
#print axioms accepted_bound
#print axioms query_bound
end V2.Sound
