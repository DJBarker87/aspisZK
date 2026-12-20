import P5.Liveness

noncomputable section
namespace V2.ZK.Honest
open PMF Polynomial V2.Sound.RO
open scoped Classical

variable {A K E : Type} [Fintype A] [Field K] {p : PMF A}
  {n d : ℕ} {a : ℝ}

/-- Start with a nonzero scalar. At step j a coefficient of the test
is the preceding value. Save the evaluation as the next value. -/
structure Chain (s : Screen p K E n d a) where
  state : Fin (n+1) → A → K
  initial : ∀ x, state 0 x ≠ 0
  index : Fin n → ℕ
  coeff : ∀ j x, (s.test j (s.other j x)).coeff (index j) = state j.castSucc x
  step : ∀ j x, (s.test j (s.other j x)).eval (s.point j x) = state j.succ x

namespace Chain
variable {s : Screen p K E n d a} (c : Chain s)

def fails (s : Screen p K E n d a) (x : A) :=
  ∃ j, (s.test j (s.other j x)).eval (s.point j x) = 0

theorem zero (x : A) (j : Fin n) (h : s.test j (s.other j x) = 0) : fails s x :=
  ⟨j,by rw [h,eval_zero]⟩

theorem survives (x : A) (h : ¬Screen.fails p s x) (i : Fin (n+1)) : c.state i x ≠ 0 := by
  induction i using Fin.induction with
  | zero => exact c.initial x
  | succ j ih =>
    rw [← c.step]
    intro e
    apply h
    refine ⟨j,fun z => ih ?_,e⟩
    rw [← c.coeff,z,coeff_zero]

include c in
theorem firstRoot (x : A) : fails s x ↔ Screen.fails p s x := by
  constructor
  · rintro ⟨j,h⟩
    by_contra hn
    exact c.survives x hn j.succ ((c.step j x).symm.trans h)
  · rintro ⟨j,_,h⟩
    exact ⟨j,h⟩

include c in
theorem bound (ha : 0 ≤ a) : chance p (fails s) ≤ d*a := by
  rw [show fails s = Screen.fails p s from funext fun x => propext (c.firstRoot x)]
  exact roots p s ha
end Chain

variable {R : Type} (p : PMF A) (g : A → R ⊕ Option A)

def noPublication (_ : List R) (t : Option (Option A)) := PMF.pure t.join.isNone

/-- An early terminal error and a retry are mutually exclusive. -/
theorem recurrence (k : ℕ) (rs : List R) :
    yes (retry p g noPublication (k+1) rs) =
      rejectRate p g * yes (retry p g noPublication k []) +
        chance p (fun x => g x = .inr none) := by
  have same (n : ℕ) (u v : List R) :
      yes (retry p g noPublication n u) = yes (retry p g noPublication n v) := by
    induction n generalizing u v with
    | zero => rfl
    | succ n ih =>
      rw [retry,retry,yes_bind,yes_bind]
      apply congrArg (avg p)
      funext i
      cases g i with
      | inl r => exact ih _ _
      | inr t => rfl
  rw [retry.eq_2,yes_bind]
  unfold rejectRate chance avg
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : g i with
  | inl r => simp [h,same k (rs ++ [r]) []]
  | inr t => cases t <;> simp [h,noPublication,yes]

theorem allErrors (k : ℕ) (rs : List R) {b e : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (he : 0 ≤ e) (hr : rejectRate p g ≤ b)
    (hs : chance p (fun x => g x = .inr none) ≤ e) :
    yes (retry p g noPublication k rs) ≤ b^k + k*e := by
  induction k generalizing rs with
  | zero => simp [retry,noPublication,yes]
  | succ k ih =>
    rw [recurrence,pow_succ',Nat.cast_succ,add_mul,one_mul]
    apply le_trans (add_le_add (mul_le_mul hr (ih []) ENNReal.toReal_nonneg hb) hs)
    rw [mul_add,add_assoc]
    exact add_le_add le_rfl (add_le_add (mul_le_of_le_one_left (by positivity) hb') le_rfl)

variable {L H : Type} [Field L] [Field H] [Algebra L H]
  [FiniteDimensional L H] {m : Finset L} (draw : A → Tape K L m)

omit [Fintype A] in
theorem early (x : A) (h : guard draw x = .inr none) : (draw x).scan = none := by
  simp only [guard] at h
  split_ifs at h <;> first | assumption | cases h

theorem eightErrors (hr : chance p (missed draw) ≤ (Rate.failure : ℝ))
    (hs : chance p (fun x => (draw x).scan = none) ≤ (Rate.scan : ℝ)) :
    yes (retry p (guard draw) noPublication 8 []) < 1992/10^13 := by
  have r : rejectRate p (guard draw) ≤ chance p (missed draw) := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    unfold missed
    dsimp only
    cases guard draw i <;> simp
    split <;> norm_num
  have s : chance p (fun x => guard draw x = .inr none) ≤ (Rate.scan : ℝ) := by
    apply le_trans _ hs
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    split_ifs <;> first | norm_num; done | exact absurd (early draw _ (by assumption)) (by assumption)
  have h := (Rat.cast_lt (K := ℝ)).mpr Rate.upper
  push_cast at h
  apply lt_of_le_of_lt (allErrors p _ 8 [] (by norm_num) (by norm_num)
    (by unfold Rate.scan; positivity) (r.trans (hr.trans h.le)) s)
  have tiny : (Rate.scan : ℝ) ≤ 1 / 2^70 := by
    unfold Rate.scan
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left tiny
    (by positivity : (0:ℝ) ≤ (8:ℕ)))) (by norm_num)

#print axioms Chain.zero
#print axioms Chain.survives
#print axioms Chain.firstRoot
#print axioms Chain.bound
#print axioms recurrence
#print axioms allErrors
#print axioms early
#print axioms eightErrors
end V2.ZK.Honest
