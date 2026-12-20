import P5.Numbers

namespace V2.Sound.RO.Rate

def line : ℚ := 128520/(2097152-20)
def density : ℚ := (atom * base^5)^10 * (accepted * base^5)^3
def trace : ℚ := (15870/base)*density
def delta : ℚ := line + trace + (47770+70386)*accepted + 2*atom
def circle : ℚ := 3*(base*atom)^16 + 3*accepted
def scan : ℚ := 1 / 2^679
def failure : ℚ := delta + circle + scan

theorem density_bound : density ≤ 1+1/2^95 := by
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have h : atom * base^5 ≤ 1+1/2^100 := rounding.trans (by norm_num)
  have hx : (0:ℚ) ≤ 1+1/2^100 := by positivity
  have hs := mul_le_mul (pow_le_pow_left₀ (mul_nonneg atom_nonneg (pow_pos hb 5).le) h 10)
    (pow_le_pow_left₀ (mul_nonneg accepted_bound.1 (pow_pos hb 5).le) circle_rounding 3)
    (pow_nonneg (mul_nonneg accepted_bound.1 (pow_pos hb 5).le) 3) (pow_nonneg hx _)
  rw [← pow_add] at hs
  exact hs.trans (inflate _ (1/2^100) _ hx (by norm_num) le_rfl (by norm_num) (by norm_num)).le

theorem upper : failure < 612911/10000000 := by
  have ha : atom ≤ 1/2^70 := (le_div_iff₀ (by positivity)).mpr small_atom
  have hb : 0 < base := lt_of_lt_of_le (by norm_num) base_lower
  have h : base * atom ≤ 1/2^39 := by
    apply (mul_le_mul_of_nonneg_left ha hb.le).trans
    unfold base
    norm_num
  have hp : (base * atom)^16 ≤ 1/2^39 :=
    (pow_le_of_le_one (mul_nonneg hb.le atom_nonneg) (h.trans (by norm_num))
      (by decide : (16:ℕ) ≠ 0)).trans h
  have ht : trace ≤ (15870/(2^31-1))*(1+1/2^95) :=
    mul_le_mul_of_nonneg_left density_bound (div_nonneg (by norm_num) hb.le)
  have hs : scan ≤ 1/2^70 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  unfold failure delta circle line
  linarith only [ht,ha,hp,hs,accepted_bound.2]

theorem eight : (612911/10000000 : ℚ)^8 < 1992 / 10^13 := by norm_num

#print axioms density_bound
#print axioms upper
#print axioms eight
end V2.Sound.RO.Rate
