import ZK.Uniform
import Mathlib.Tactic.Linarith

noncomputable section
namespace V2.ZK
open PMF
open scoped Classical

variable {A R T V : Type}

def yes (p : PMF Bool) := (p true).toReal

/-- Statistical distance bounded against every randomised binary test. -/
def Close (p q : PMF V) (ε : ℝ) :=
  ∀ k : V → PMF Bool, |yes (p.bind k) - yes (q.bind k)| ≤ ε

theorem Close.trans {p q s : PMF V} {a b : ℝ} (h : Close p q a) (g : Close q s b) :
    Close p s (a + b) :=
  fun k => (abs_sub_le _ _ _).trans (add_le_add (h k) (g k))

theorem Close.mono {p q : PMF V} {a b : ℝ} (h : Close p q a) (le : a ≤ b) :
    Close p q b := fun k => (h k).trans le

theorem Close.same (p : PMF V) : Close p p 0 := by intro k; simp

theorem Close.one (p q : PMF V) : Close p q 1 := by
  have ub (z : PMF Bool) : yes z ≤ 1 := by
    simpa [yes] using ENNReal.toReal_mono ENNReal.one_ne_top (z.coe_le_one true)
  have lb (z : PMF Bool) : 0 ≤ yes z := ENNReal.toReal_nonneg
  intro k
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (lb _)).trans (ub _),
    (sub_le_self _ (lb _)).trans (ub _)⟩

def avg [Fintype A] (p : PMF A) (f : A → ℝ) := ∑ a, (p a).toReal * f a

theorem yes_bind [Fintype A] (p : PMF A) (f : A → PMF Bool) :
    yes (p.bind f) = avg p (fun a => yes (f a)) := by
  unfold yes avg
  rw [bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · exact fun a _ => ENNReal.mul_ne_top (p.apply_ne_top _) ((f a).apply_ne_top _)

theorem mixture [Fintype A] (p : PMF A) (f g : A → PMF V) (d : A → ℝ)
    (h : ∀ a, Close (f a) (g a) (d a)) : Close (p.bind f) (p.bind g) (avg p d) := by
  intro k
  rw [bind_bind, bind_bind, yes_bind, yes_bind]
  unfold avg
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h i k) ENNReal.toReal_nonneg

/-- A fresh tape on each call. An exception on the scan is a terminal T,
    while an out-of-domain or rank rejection has a reason in R. -/
def retry (p : PMF A) (guard : A → R ⊕ T) (finish : List R → Option T → PMF V) :
    ℕ → List R → PMF V
  | 0, rs => finish rs none
  | n+1, rs => p.bind fun a => match guard a with
    | .inl r => retry p guard finish n (rs ++ [r])
    | .inr t => finish rs (some t)

variable (p : PMF A) (guard : A → R ⊕ T)

/-- The distribution of all disclosed reasons and the stopping index is
    common to every witness, including when the prover runs out of attempts. -/
theorem retry_history (emit : List R → Option T → PMF V) (n : ℕ) (rs : List R) :
    (retry p guard (fun l t => (emit l t).map (fun v => (l, t.isSome, v))) n rs).map
      (fun x => (x.1, x.2.1)) =
    retry p guard (fun l t => PMF.pure (l, t.isSome)) n rs := by
  induction n generalizing rs with
  | zero =>
    rw [retry, retry, map_comp]
    exact PMF.map_const (emit rs none) (rs, false)
  | succ n ih =>
    rw [retry, retry, PMF.map_bind]
    apply congrArg (PMF.bind p)
    funext a
    cases hg : guard a with
    | inl r => simpa only [hg] using ih (rs ++ [r])
    | inr t => simp only [map_comp]; exact PMF.map_const (emit rs (some t)) (rs, true)

variable [Fintype A]
def rejectRate := avg p (fun a => if (guard a).isLeft then 1 else 0)

theorem exhaustion (n : ℕ) (rs : List R) :
    yes (retry p guard (fun _ t => PMF.pure t.isNone) n rs) = rejectRate p guard ^ n := by
  induction n generalizing rs with
  | zero => simp [retry, yes]
  | succ n ih =>
    rw [retry, yes_bind, pow_succ']
    unfold rejectRate avg at *
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    cases hg : guard a with
    | inl r => simp only [hg, Sum.isLeft, if_true, mul_one, ih]
    | inr t => simp [hg, yes]

theorem mass : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h, ENNReal.toReal_one]

/-- Bad tapes cost their unconditional mass. A rejection can only continue
    with a fresh independent tape. -/
theorem retry_bound (real sim : List R → Option T → PMF V)
    (cost : A → ℝ) (nonneg : ∀ a, 0 ≤ cost a)
    {e abort : ℝ} (he : 0 ≤ e) (budget : avg p cost ≤ e)
    (stop : ∀ rs, Close (real rs none) (sim rs none) abort)
    (term : ∀ rs a t, guard a = .inr t →
      Close (real rs (some t)) (sim rs (some t)) (cost a)) (n : ℕ) (rs : List R) :
    Close (retry p guard real n rs) (retry p guard sim n rs)
      (rejectRate p guard ^ n * abort + n * e) := by
  induction n generalizing rs with
  | zero => simpa [retry] using stop rs
  | succ n ih =>
    rw [retry, retry]
    let d := fun a => (if (guard a).isLeft then (1 : ℝ) else 0) *
      (rejectRate p guard ^ n * abort) + n * e + cost a
    refine (mixture p _ _ d ?_).mono ?_
    · intro a
      dsimp [d]
      cases hg : guard a with
      | inl r =>
        simp only [Sum.isLeft, if_true, one_mul]
        exact (ih _).mono (le_add_of_nonneg_right (nonneg a))
      | inr t =>
        simp only [Sum.isLeft, Bool.false_eq_true, if_false, zero_mul, zero_add]
        exact (term rs a t hg).mono (le_add_of_nonneg_left (by positivity))
    · calc
        avg p d = rejectRate p guard * (rejectRate p guard ^ n * abort) +
            (∑ a, (p a).toReal) * (n * e) + avg p cost := by
          unfold d rejectRate avg
          simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        _ ≤ _ := by
          rw [mass, one_mul, ← mul_assoc, ← pow_succ', Nat.cast_succ, add_mul, one_mul,
            ← add_assoc]
          exact add_le_add le_rfl budget

/-- If the simulator might differ on exhaustion, charge all eight failures.
    The sampler comparison is for the entire call, across all eight tapes. -/
theorem eight (real sim : List R → Option T → PMF V) (actual : PMF V)
    (rate : rejectRate p guard ≤ 0.061292)
    (good : ∀ rs t, real rs (some t) = sim rs (some t))
    {bias : ℝ} (sampler : Close actual (retry p guard real 8 []) bias) :
    Close actual (retry p guard sim 8 []) (0.061292 ^ 8 + bias) := by
  have h := retry_bound p guard real sim (fun _ => 0) (fun _ => le_rfl)
    (e := 0) le_rfl (by simp [avg]) (fun _ => Close.one _ _)
    (fun rs _ t _ => by rw [good]; exact Close.same _) 8 []
  rw [add_comm]
  apply (sampler.trans h).mono
  simp only [mul_one, mul_zero, add_zero]
  exact add_le_add le_rfl (pow_le_pow_left₀ (by
    unfold rejectRate avg
    apply Finset.sum_nonneg
    intro a _
    apply mul_nonneg ENNReal.toReal_nonneg
    dsimp only; split <;> simp) rate _)

/-- With identical exhaustion errors there is no rejection-rate term. -/
theorem matched (real sim : List R → Option T → PMF V)
    (bad : A → Prop) {e : ℝ} (he : 0 ≤ e)
    (budget : avg p (fun a => if bad a then 1 else 0) ≤ e)
    (stop : ∀ rs, real rs none = sim rs none)
    (ok : ∀ rs a t, guard a = .inr t → ¬bad a → real rs (some t) = sim rs (some t)) :
    Close (retry p guard real 8 []) (retry p guard sim 8 []) (8 * e) := by
  have h := retry_bound p guard real sim (fun a => if bad a then 1 else 0)
    (fun a => by split <;> simp) he budget
    (fun rs => by rw [stop]; exact Close.same _)
    (fun rs a t ht => by
      split
      · exact Close.one _ _
      · rename_i ha; rw [ok rs a t ht ha]; exact Close.same _) 8 []
  simpa using h

#print axioms Close.trans
#print axioms Close.mono
#print axioms Close.same
#print axioms Close.one
#print axioms yes_bind
#print axioms mixture
#print axioms retry_history
#print axioms exhaustion
#print axioms mass
#print axioms retry_bound
#print axioms eight
#print axioms matched
end V2.ZK
