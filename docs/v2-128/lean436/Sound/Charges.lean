import Sound.Numbers

open Finset
namespace V2.Sound

inductive Test where
  | copy | theta | equality | mu | eta | masked | ood | affineBatch | kappa
  | fold₀ | fold₁ | queries | residual | finalBatch | finalRounds
  deriving DecidableEq

open Test

def others : Finset Test :=
  {copy, theta, equality, mu, eta, masked, ood, affineBatch, kappa,
   fold₀, fold₁, residual, finalBatch, finalRounds}

def tests := insert queries others

theorem all_tests (i : Test) : i ∈ tests := by cases i <;> decide

/-- In transcript order. The affine row includes the subspace and
functional discrepancies. The two fold rows include degree-six errors. -/
def rowCost (a c x y z h : ℚ) : Test → ℚ
  | copy => 469 * (3724*a)^2
  | theta => 32*469*a
  | equality => 10*469*a
  | mu => 4*469*a
  | eta => 469*a
  | masked => 270*469*a
  | ood => 109746 * (1024*c)^3
  | affineBatch => (29*x+2*469)*a^2
  | kappa => 7*469*a
  | fold₀ => (y+6*469)*a^2
  | fold₁ => (z+6*469)*a^2
  | queries => h
  | residual => 40*a
  | finalBatch => a
  | finalRounds => 12*a

theorem pair_count : Nat.choose 469 2 = 109746 := by
  rw [Nat.choose_two_right]

def cost := rowCost atom accepted k0 k1 k2 H
def R := ∑ i ∈ tests, cost i

private theorem collect (a c x y z h : ℚ) :
    ∑ i ∈ others, rowCost a c x y z h i =
      152009*a + (469*3724^2 + 14*469 + 29*x+y+z)*a^2 + 109746*(1024*c)^3 := by
  simp [others, sum_insert, rowCost]
  ring

private theorem estimate (a c x y z h B : ℚ) (ha : 0 ≤ a)
    (hc : 0 ≤ c) (hc' : c ≤ 2*a) (hx : x ≤ B) (hy : y ≤ B) (hz : z ≤ B)
    (big : (1000:ℚ)^5 ≤ B) (small : a * (B * 1024) ≤ 1) :
    ∑ i ∈ others, rowCost a c x y z h i ≤ 152010 * a := by
  rw [collect]
  have hb : 1 ≤ B := (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 1000)).trans big
  have aa : a ≤ 1 := by
    apply le_trans _ small
    exact le_mul_of_one_le_right ha (one_le_mul_of_one_le_of_one_le hb (by norm_num))
  have cube : c^3 ≤ 8*a^2 := by
    have c₁ := pow_le_pow_left₀ hc hc' 3
    have c₂ := mul_le_mul_of_nonneg_left aa (sq_nonneg a)
    linarith only [c₁, c₂]
  have coeff : 469*3724^2 + 14*469 + 29*x+y+z ≤ 32*B := by
    linarith only [hx,hy,hz,big]
  have linear := mul_le_mul_of_nonneg_right coeff (sq_nonneg a)
  have cubic := mul_le_mul_of_nonneg_right big (sq_nonneg a)
  have total := mul_le_mul_of_nonneg_right small ha
  linarith only [linear, cubic, total, cube, mul_nonneg (zero_le_one.trans hb) (sq_nonneg a)]

theorem others_bound : ∑ i ∈ others, cost i ≤ (4/100) * unit133 := by
  have big : (1000:ℚ)^5 ≤ 2^60 := by
    apply le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (1000:ℚ) ≤ 2^10) 5)
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by decide)
  have small : atom * (2^60 * 1024) ≤ 1 := by
    rw [show (1024:ℚ) = 2^10 by norm_num, ← pow_add]
    exact small_atom
  exact (estimate _ _ _ _ _ H _ atom_nonneg accepted_bound.1 accepted_bound.2
    (cap_bound k0 (by unfold k0; omega)) (cap_bound k1 (by unfold k1; omega))
    (cap_bound k2 (by unfold k2; omega)) big small).trans other_scaled

theorem cost_nonneg (i : Test) : 0 ≤ cost i := by
  suffices ∀ a c x y z h : ℚ, 0 ≤ a → 0 ≤ c → 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ h →
      0 ≤ rowCost a c x y z h i from
    this _ _ _ _ _ _ atom_nonneg accepted_bound.1 (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  intro a c x y z h ha hc hx hy hz hh
  cases i <;> unfold rowCost <;> positivity

def readLimit := (659/1000) * unit133
def submitLimit := (7/10) * unit133

theorem read_bound (i : Test) : cost i ≤ readLimit := by
  by_cases h : i = queries
  · subst i
    exact query_bound
  have hi := (mem_insert.mp (all_tests i)).resolve_left h
  exact (single_le_sum (f := cost) (fun j _ => cost_nonneg j) hi).trans
    (others_bound.trans (mul_le_mul_of_nonneg_right (by norm_num) unit_pos.le))

theorem submission_bound : R ≤ submitLimit := by
  rw [R, tests, sum_insert (by decide : queries ∉ others)]
  apply le_trans (add_le_add (read_bound queries) others_bound)
  unfold readLimit submitLimit
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) unit_pos.le

theorem stark_terms (i : Test) : cost i < unit133 ∧ R < unit133 := by
  exact ⟨(read_bound i).trans_lt (mul_lt_of_lt_one_left unit_pos (by norm_num)),
    submission_bound.trans_lt (mul_lt_of_lt_one_left unit_pos (by norm_num))⟩

/-- Exact fifth and second power comparisons for exponents 133.6 and 133.5. -/
theorem fractional_limits :
    readLimit^5 < 1 / 2^668 ∧ submitLimit^2 < 1 / 2^267 := by
  constructor
  · rw [readLimit, mul_pow, show 668 = 3 + 133*5 by decide, pow_add, pow_mul,
      ← one_div_mul_one_div, unit133, one_div_pow]
    exact mul_lt_mul_of_pos_right fractions.1
      (one_div_pos.mpr (pow_pos (pow_pos (by norm_num) _) _))
  · rw [submitLimit, mul_pow, show 267 = 1 + 133*2 by decide, pow_add,
      pow_mul, ← one_div_mul_one_div, pow_one, unit133, one_div_pow]
    exact mul_lt_mul_of_pos_right fractions.2
      (one_div_pos.mpr (pow_pos (pow_pos (by norm_num) _) _))

#print axioms fractional_limits
#print axioms pair_count
#print axioms read_bound
#print axioms submission_bound
#print axioms stark_terms
end V2.Sound
