import ZK.Sampler
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
namespace V2.ZK
open PMF
open scoped Classical

/-- Number of internal labels allowed across all eight attempts. -/
def cap : ℝ := 2 ^ 28

def oracle (Q U : ℕ) : ℝ := (cap ^ 2 + 2 * cap * (Q + 1)) / U
def tail (U : ℕ) : ℝ := 8 * (3 / (U : ℝ) + 29595 / 2 ^ 496)
def atom (U f : ℕ) : ℝ := (⌈(U : ℝ) / f⌉₊ : ℝ) / U

def charge (Q U f : ℕ) : ℝ :=
  oracle Q U + tail U + 8 * 3072 * rejected U f ^ 2 + 8 * (272 * atom U f)

/-- Record a common experiment with events outside which the two views agree.
    Each event can refer to an entire adaptive history. -/
theorem union {X I V : Type} [Fintype X] [Fintype I] (p : PMF X)
    (real sim : X → PMF V) (bad : I → X → Prop)
    (agree : ∀ x, (∀ i, ¬bad i x) → real x = sim x)
    (cost : I → ℝ) (h : ∀ i, avg p (fun x => if bad i x then 1 else 0) ≤ cost i) :
    Close (p.bind real) (p.bind sim) (∑ i, cost i) := by
  let flag := fun i x => if bad i x then (1 : ℝ) else 0
  refine (mixture p real sim (fun x => ∑ i, flag i x) ?_).mono ?_
  · intro x
    have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ flag i x := by unfold flag; split <;> simp
    by_cases ok : ∀ i, ¬bad i x
    · rw [agree x ok]
      exact (Close.same _).mono (Finset.sum_nonneg nn)
    · push Not at ok
      obtain ⟨i, hi⟩ := ok
      apply (Close.one _ _).mono
      simpa [flag, hi] using Finset.single_le_sum nn (Finset.mem_univ i)
  · unfold avg
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun i _ => h i)

def dy (n : ℕ) : ℝ := ((2 : ℝ)^n)⁻¹

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem dy_le {n m : ℕ} (h : m ≤ n) : dy n ≤ dy m :=
  inv_anti₀ (by positivity : 0 < (2 : ℝ)^m)
    (pow_le_pow_right₀ (by norm_num) h)

theorem dy_add (a b : ℕ) : dy (a+b) = dy a * dy b := by
  rw [dy, pow_add, mul_inv, dy, dy]

theorem shrink (a b : ℕ) : (2 : ℝ)^a * dy (a+b) = dy b := by
  rw [dy_add, ← mul_assoc, dy, mul_inv_cancel₀ (by positivity), one_mul]

variable {U f Q : ℕ}

/-- The exact ceiling is unnecessary. Bernoulli's inequality bounds the
    loss from replacing 2^31 by 2^31 - 1 in each of five coordinates. -/
theorem atom_le (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5) :
    atom U f ≤ 1025 / 1024 * dy 155 := by
  have hp : (0 : ℝ) < U := hu.symm ▸ (by positivity : (0 : ℝ) < 2^256)
  have tiny : dy 31 ≤ 1 / 16384 := (dy_le (by decide : 14 ≤ 31)).trans
    (by unfold dy; norm_num)
  have lower : 1 ≤ 2049 / 2048 * (f : ℝ) * dy 155 := by
    have fac : (f : ℝ) * dy 155 = (1 + -dy 31)^5 := by
      rw [hf, show dy 155 = dy 31 ^ 5 by rw [dy, dy, inv_pow, ← pow_mul], ← mul_pow,
        sub_mul, one_mul, show (2 : ℝ)^31 * dy 31 = 1 from mul_inv_cancel₀ (by positivity),
        sub_eq_add_neg]
    rw [mul_assoc, fac]
    have bern := one_add_mul_le_pow (a := -dy 31) (by linarith) 5
    push_cast at bern
    linarith only [bern, tiny]
  have inv : 1 / (f : ℝ) ≤ 2049 / 2048 * dy 155 := by
    have pos : (0 : ℝ) < f := by
      rw [hf]
      exact pow_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by decide))) _
    apply (div_le_iff₀ pos).mpr
    rwa [mul_right_comm]
  have extra : 1 / (U : ℝ) ≤ 1 / 4096 * dy 155 := by
    rw [hu, one_div]
    refine (dy_le (by decide : 12+155 ≤ 256)).trans ?_
    rw [dy_add]
    exact mul_le_mul_of_nonneg_right (by unfold dy; norm_num) (dy_pos _).le
  calc
    atom U f ≤ ((U : ℝ) / f + 1) / U :=
      div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity)).le hp.le
    _ = 1 / (f : ℝ) + 1 / U := by
      rw [add_div, div_right_comm, div_self hp.ne']
    _ ≤ _ := by linarith only [inv, extra, dy_pos 155]

theorem rejection_le (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5)
    (pos : 0 < f) : rejected U f ^ 2 ≤ dy 202 := by
  have rem : ((U % f : ℕ) : ℝ) ≤ (f : ℝ) := by exact_mod_cast (Nat.mod_lt U pos).le
  have upper : (f : ℝ) ≤ 2^155 := by
    rw [hf, show (2 : ℝ)^155 = ((2 : ℝ)^31)^5 by rw [← pow_mul]]
    apply pow_le_pow_left₀ _ (sub_le_self _ zero_le_one)
    exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  have h : rejected U f ≤ dy 101 := by
    rw [rejected, div_eq_mul_inv, hu]
    exact (mul_le_mul_of_nonneg_right (rem.trans upper) (dy_pos 256).le).trans_eq
      (shrink 155 101)
  exact (pow_le_pow_left₀ (by unfold rejected; positivity) h 2).trans_eq
    (by rw [sq, ← dy_add])

theorem oracle_le (hu : (U : ℝ) = 2^256) (hq : Q ≤ 2^96) :
    oracle Q U ≤ dy 200 + (dy 131 + dy 227) := by
  have q : (Q : ℝ) ≤ 2^96 := by exact_mod_cast hq
  have c : 2 * cap = (2 : ℝ)^29 := (pow_succ' _ 28).symm
  have c2 : cap^2 = (2 : ℝ)^56 := (pow_mul _ 28 2).symm
  rw [oracle, c2, c, hu, div_eq_mul_inv, add_mul, mul_assoc, mul_left_comm,
    show ((2 : ℝ)^256)⁻¹ = dy 256 from rfl]
  rw [shrink 56 200, shrink 29 227, add_mul, one_mul]
  exact add_le_add le_rfl (add_le_add
    ((mul_le_mul_of_nonneg_right q (dy_pos 227).le).trans_eq (shrink 96 131)) le_rfl)

theorem tail_le (hu : (U : ℝ) = 2^256) : tail U ≤ 8 * (3 + 29595) * dy 200 := by
  rw [tail, hu, div_eq_mul_inv, div_eq_mul_inv, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (dy_le (by decide : 200 ≤ 256)) (by norm_num))
    (mul_le_mul_of_nonneg_left (dy_le (by decide : 200 ≤ 496)) (by norm_num))) (by norm_num)

/-- The power of two from the external reads is only the leading term. -/
theorem charge_le (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5)
    (pos : 0 < f) (hq : Q ≤ 2^96) :
    charge Q U f ≤ (1 + 13 / 100000) * dy 131 := by
  have carry : 262144 * dy 200 ≤ dy 155 := by
    rw [show (262144 : ℝ) = 2^18 by norm_num, shrink 18 182]
    exact dy_le (by decide)
  have small : dy 155 = 1 / 4096 * (1 / 4096 * dy 131) := by
    rw [dy_add 12 143, dy_add 12 131, show dy 12 = 1 / 4096 by unfold dy; norm_num]
  have r := (rejection_le hu hf pos).trans (dy_le (by decide : 200 ≤ 202))
  have j := oracle_le hu hq
  have t := tail_le hu
  have a := atom_le hu hf
  have extra := dy_le (by decide : 200 ≤ 227)
  unfold charge
  linarith only [carry, small, r, j, t, a, extra, dy_pos 200, dy_pos 131]

theorem strict_exponent :
    (1 + 13 / 100000) * dy 131 < (2 : ℝ) ^ (-130.9998 : ℝ) := by
  have factor : 1 + 13 / 100000 < (2 : ℝ) ^ (0.0002 : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    apply lt_of_lt_of_le _ (Real.add_one_le_exp _)
    linarith only [Real.log_two_gt_d9]
  rw [show (-130.9998 : ℝ) = 0.0002 + -((131 : ℕ) : ℝ) by norm_num,
    Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
  exact mul_lt_mul_of_pos_right factor (dy_pos _)

/-- One event per potential collision or guess. No independence between
    events, or between the observer's successive queries, is required. -/
theorem sites {X I V : Type} [Fintype X] [Fintype I] (p : PMF X)
    (real sim : X → PMF V) (hit : I → X → Prop)
    (agree : ∀ x, (∀ i, ¬hit i x) → real x = sim x)
    (rare : ∀ i, avg p (fun x => if hit i x then 1 else 0) ≤ 1 / (U : ℝ)) :
    Close (p.bind real) (p.bind sim) (Fintype.card I / (U : ℝ)) := by
  have h := union p real sim hit agree (fun _ => 1 / (U : ℝ)) rare
  simpa [nsmul_eq_mul, div_eq_mul_inv] using h

/-- The leading term alone rules out rounding the charge down to 2^(-131). -/
theorem leading (hu : (U : ℝ) = 2^256) (hq : Q = 2^96) :
    dy 131 < oracle Q U := by
  have q : (Q : ℝ) = 2^96 := by exact_mod_cast hq
  have c : 2 * cap = (2 : ℝ)^29 := (pow_succ' _ 28).symm
  have c2 : cap^2 = (2 : ℝ)^56 := (pow_mul _ 28 2).symm
  rw [oracle, c2, c, hu, div_eq_mul_inv, add_mul, mul_assoc, mul_left_comm,
    show ((2 : ℝ)^256)⁻¹ = dy 256 from rfl, shrink 56 200, shrink 29 227,
    q, add_mul, one_mul, shrink 96 131]
  exact lt_add_of_pos_of_le (dy_pos 200) (le_add_of_nonneg_right (dy_pos 227).le)

/-- Compose both oracle comparisons with the reserved coin experiment and
    the fresh-tape retry law. The two site counts share one query budget. -/
theorem compose {A R T K V : Type} [Fintype A] [Fintype K] [Nonempty K]
    [NeZero U] [NeZero f] (decode : Fin f ≃ K)
    (real sim : PMF V) (left right : ℕ)
    (count : (left : ℝ) + right ≤ cap ^ 2 + 2 * cap * (Q + 1))
    (n : ℕ) (reserved : (n : ℝ) = 8 * 3072) (finish : List (Option K) → PMF V)
    (before : Close real (rows (twice decode U) finish n []) (left / (U : ℝ) + tail U))
    (p : PMF A) (guard : A → R ⊕ T)
    (actual dummy : List R → Option T → PMF V)
    (uniform : rows ((uniformOfFintype K).map some) finish n [] = retry p guard actual 8 [])
    (cost : A → ℝ) (nonneg : ∀ a, 0 ≤ cost a)
    (rare : avg p cost ≤ 272 * atom U f)
    (stop : ∀ rs, actual rs none = dummy rs none)
    (pass : ∀ rs a t, guard a = .inr t → Close (actual rs (some t)) (dummy rs (some t)) (cost a))
    (after : Close (retry p guard dummy 8 []) sim (right / (U : ℝ))) :
    Close real sim (min 1 (charge Q U f)) := by
  have coins := rows_bound (U := U) decode finish n []
  rw [reserved, uniform] at coins
  have middle := retry_bound p guard actual dummy cost nonneg
    (by unfold atom; positivity) rare (fun rs => by rw [stop]; exact Close.same _) pass 8 []
  simp only [mul_zero, zero_add, Nat.cast_ofNat] at middle
  have joint := ((before.trans coins).trans middle).trans after
  have sum : (left : ℝ) / U + right / (U : ℝ) ≤ oracle Q U := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right count (by positivity)
  have bound : Close real sim (charge Q U f) := by
    apply joint.mono
    unfold charge
    linarith only [sum]
  exact fun k => le_min (Close.one _ _ k) (bound k)

theorem single_proof {V : Type} {real sim : PMF V}
    (bound : Close real sim (min 1 (charge Q U f)))
    (hu : (U : ℝ) = 2^256) (hf : (f : ℝ) = ((2 : ℝ)^31 - 1)^5)
    (pos : 0 < f) (hq : Q ≤ 2^96) (k : V → PMF Bool) :
    |yes (real.bind k) - yes (sim.bind k)| < (2 : ℝ) ^ (-130.9998 : ℝ) :=
  lt_of_le_of_lt ((bound k).trans ((min_le_right _ _).trans (charge_le hu hf pos hq)))
    strict_exponent

#print axioms union
#print axioms dy_pos
#print axioms dy_le
#print axioms dy_add
#print axioms shrink
#print axioms atom_le
#print axioms rejection_le
#print axioms oracle_le
#print axioms tail_le
#print axioms charge_le
#print axioms strict_exponent
#print axioms sites
#print axioms leading
#print axioms compose
#print axioms single_proof
end V2.ZK
