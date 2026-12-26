import P4.Schedule

namespace V2.Sound.RO
open Finset

/-- Avoid expanding a high power of a ratio of large integers. -/
theorem power_bound (x : ℚ) (hx : 0 ≤ x) (n : ℕ) :
    (1+x)^n * (1-n*x) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    have h := mul_nonneg (show (0:ℚ) ≤ n+1 by positivity) (sq_nonneg x)
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h] :
      (1+x)*(1-(n+1)*x) ≤ 1-n*x) (by positivity)) ih

theorem inflate (y x : ℚ) (n : ℕ) (hy : 0 ≤ y) (hx : 0 ≤ x)
    (up : y ≤ 1+x) (small : n*x < 1)
    (room : 1 < (1+1/(2:ℚ)^95)*(1-n*x)) : y^n < 1+1/(2:ℚ)^95 := by
  apply (mul_lt_mul_iff_left₀ (sub_pos.mpr small)).mp
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hy up n)
    (sub_nonneg.mpr small.le)).trans_lt ((power_bound x hx n).trans_lt room)

theorem rounding : atom * base^5 ≤ 1+1/2^101 := by
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have hf : base^5 ≤ (2:ℚ)^155 := by
    rw [show 155 = 31*5 by decide,pow_mul]
    exact pow_le_pow_left₀ hb.le (sub_le_self _ zero_le_one) _
  have u : (0:ℚ) < 2^256 := by positivity
  have h := Nat.ceil_lt_add_one (div_nonneg u.le (pow_pos hb 5).le)
  rw [atom,div_mul_eq_mul_div,div_le_iff₀ u]
  apply le_trans (mul_le_mul_of_nonneg_right h.le (pow_pos hb 5).le)
  rw [add_mul,div_mul_cancel₀ _ (pow_pos hb _).ne',one_mul]
  exact (add_le_add le_rfl hf).trans (by norm_num)

theorem circle_rounding : accepted * base^5 ≤ 1+1/2^100 := by
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have ha : base * atom ≤ 1 / 2^120 := by
    rw [le_div_iff₀ (by positivity : (0:ℚ) < 2^120),mul_comm base,mul_assoc]
    have hu : base * 2^120 ≤ (2:ℚ)^154 := by
      unfold base
      exact (mul_le_mul_of_nonneg_right (sub_le_self ((2:ℚ)^31) zero_le_one) (by positivity :
        (0:ℚ) ≤ 2^120)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide))
    apply (mul_le_mul_of_nonneg_left hu atom_nonneg).trans
    have h := atom_scaled
    rw [show 155 = 154+1 by decide,pow_succ,← mul_assoc] at h
    linarith only [h]
  rw [accepted,div_mul_eq_mul_div,div_le_iff₀ (by linarith only [ha] :
    0 < 1 - base * atom)]
  linarith only [ha,rounding]

theorem factor_small : factor - 1 < 1/(2:ℚ)^95 := by
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  rw [sub_lt_iff_lt_add,add_comm,factor,max_lt_iff,max_lt_iff]
  refine ⟨⟨by norm_num,inflate _ (1/2^101) 58 (mul_nonneg atom_nonneg (by positivity))
    (by positivity) rounding (by norm_num) (by norm_num)⟩,?_⟩
  have hs := sub_nonneg.mpr (show base ≤ base^5 from
    le_self_pow₀ ((by norm_num : (1:ℚ) ≤ 200).trans base_lower) (by decide))
  exact inflate _ (1/2^100) 3 (mul_nonneg accepted_bound.1 hs) (by positivity)
    ((mul_le_mul_of_nonneg_left (sub_le_self _ hb.le) accepted_bound.1).trans circle_rounding)
    (by norm_num) (by norm_num)

theorem lower (k n q l : ℕ) (hk : l+q ≤ k+1) (hq : q ≤ n) :
    ((l : ℚ) / n)^q ≤ (k.choose q : ℚ) / n.choose q := by
  have lo (i : ℕ) (hi : i ≤ q) : l^i ≤ k.descFactorial i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ,pow_succ']
      exact Nat.mul_le_mul (by omega) (ih (by omega))
  have upper (i : ℕ) : n.descFactorial i ≤ n^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.descFactorial_succ,pow_succ']
      exact Nat.mul_le_mul (Nat.sub_le _ _) ih
  by_cases hn : n = 0
  · subst n
    have : q = 0 := by omega
    simp [this]
  have h := Nat.mul_le_mul (lo q le_rfl) (upper q)
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_left_comm, mul_assoc] at h
  have h' := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos q)
  have nq := Nat.choose_pos hq
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h'

theorem factor_read : factor * readLimit < R := by
  have hq : (643/1000)*unit133 ≤ H := by
    apply le_trans _ (lower 25487 N 21 25467 (by decide) (by decide))
    unfold unit133 N
    norm_num
  have ha : 1/(2:ℚ)^155 ≤ atom := by
    have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
    have hu : (0:ℚ) < 2^256 := by positivity
    have hf : base^5 ≤ (2:ℚ)^155 := by
      rw [show 155 = 31*5 by decide,pow_mul]
      exact pow_le_pow_left₀ hb.le (sub_le_self _ zero_le_one) _
    apply le_trans (one_div_le_one_div_of_le (pow_pos hb _) hf)
    apply le_trans _ (div_le_div_of_nonneg_right (Nat.le_ceil ((2:ℚ)^256/base^5)) hu.le)
    rw [div_right_comm,div_self hu.ne']
  have hm : 270*469*atom ≤ ∑ i ∈ others, cost i :=
    single_le_sum (f := cost) (fun i _ => cost_nonneg i)
      (by decide : Test.masked ∈ others)
  rw [R,tests,sum_insert (by decide : Test.queries ∉ others)]
  apply lt_of_lt_of_le _ (add_le_add hq hm)
  have up : factor ≤ 1+1/2^95 := by linarith only [factor_small]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right up
    (show 0 ≤ readLimit by unfold readLimit; exact mul_nonneg (by norm_num) unit_pos.le))
  unfold readLimit unit133
  linarith only [ha]

#print axioms lower
#print axioms factor_read
#print axioms power_bound
#print axioms inflate
#print axioms rounding
#print axioms circle_rounding
#print axioms factor_small
end V2.Sound.RO
