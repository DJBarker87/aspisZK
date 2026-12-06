import AspisRROperational

/-! Probability transport through actual shared-table Program contexts. Tables
are advanced by the whole prefix trace; no independent oracle is introduced. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.LazyContext
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling AspisV8PairedCommitment
variable {I A O R : Type} [Fintype A] [Nonempty A] [DecidableEq I]

def finalTable (t : Table I A) (log : List (I × A)) : Table I A :=
  log.foldl (fun tab av => put tab av.1 av.2) t

def Bounded {X : Type} (f : X → ℚ) : Prop := ∀ x, 0 ≤ f x ∧ f x ≤ 1

theorem mean_mono {f g : A → ℚ} (h : ∀ a, f a ≤ g a) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

theorem mean_affine (f : A → ℚ) (B e : ℚ) :
    mean (fun a => B * (f a + e)) = B * (mean f + e) := by
  have hc : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [mean, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  <;> ring

theorem bounds (P : Program I A O) (t : Table I A) (f : View I A O → ℚ)
    (hf : Bounded f) : 0 ≤ lazyMean P t f ∧ lazyMean P t f ≤ 1 := by
  induction P generalizing t f with
  | done o => exact hf ([],o)
  | ask i k ih =>
    simp only [lazyMean]
    split
    · exact ih _ _ _ (fun r => hf ((i,_)::r.1,r.2))
    · have hb : ∀ a, 0 ≤ lazyMean (k a) (put t i a)
          (fun r => f ((i,a)::r.1,r.2)) ∧
          lazyMean (k a) (put t i a) (fun r => f ((i,a)::r.1,r.2)) ≤ 1 :=
        fun a => ih a _ _ (fun r => hf ((i,a)::r.1,r.2))
      constructor
      · simpa only [mean_const] using mean_mono (fun a => (hb a).1)
      · simpa only [mean_const] using mean_mono (fun a => (hb a).2)

/-- Exact sequential law with retained duplicate reads and final prefix table. -/
theorem bind_law (P : Program I A O) (k : O → Program I A R)
    (t : Table I A) (f : View I A R → ℚ) :
    lazyMean (bind P k) t f = lazyMean P t (fun r =>
      lazyMean (k r.2) (finalTable t r.1) (fun s => f (r.1 ++ s.1,s.2))) := by
  induction P generalizing t f with
  | done o => rfl
  | ask i next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind, lazyMean]
    cases ht : t i with
    | none =>
      simp only [ht]
      apply mean_congr
      intro a
      rw [ih]
      rfl
    | some a =>
      simp only [ht]
      rw [ih]
      have hp : put t i a = t := by
        funext j
        by_cases hj : j = i
        · subst j; simp [put, ht]
        · simp [put, hj]
      simp only [finalTable, List.foldl_cons, hp, List.cons_append]

/-- A common prefix transports a conditional suffix bound. The suffix is
conditioned on the actual final table, with the full prefix log prepended. -/
theorem shared_prefix (P : Program I A O) (k l : O → Program I A R)
    (t : Table I A) (f : View I A R → ℚ) (B e : ℚ)
    (step : ∀ o t' f', Bounded f' →
      lazyMean (k o) t' f' ≤ B * (lazyMean (l o) t' f' + e))
    (hf : Bounded f) :
    lazyMean (bind P k) t f ≤ B * (lazyMean (bind P l) t f + e) := by
  induction P generalizing t f with
  | done o => exact step o t f hf
  | ask i next ih =>
    simp only [AspisV8R19.OracleProgramOps.bind, lazyMean]
    cases ht : t i with
    | some a =>
      simp only [ht]
      exact ih a _ _ (fun r => hf ((i,a)::r.1,r.2))
    | none =>
      simp only [ht]
      calc
        _ ≤ mean (fun a => B * (lazyMean (bind (next a) l) (put t i a)
            (fun r => f ((i,a)::r.1,r.2)) + e)) :=
          mean_mono (fun a => ih a _ _ (fun r => hf ((i,a)::r.1,r.2)))
        _ = _ := mean_affine _ _ _

/-- Full-record per-call domination lifts through ANY adaptive continuation,
including the verifier and the combined-log extractor event. This is derived
from a bound on the call law, not a premise about a whole experiment. -/
theorem postprocess (P Q : Program I A O) (k : O → Program I A R)
    (t : Table I A) (f : View I A R → ℚ) (B e : ℚ)
    (callDensity : ∀ g, Bounded g → lazyMean P t g ≤ B * (lazyMean Q t g + e))
    (hf : Bounded f) :
    lazyMean (bind P k) t f ≤ B * (lazyMean (bind Q k) t f + e) := by
  rw [bind_law, bind_law]
  apply callDensity
  intro r
  exact bounds _ _ _ (fun s => hf (r.1 ++ s.1,s.2))

#print axioms mean_mono
#print axioms mean_affine
#print axioms bounds
#print axioms bind_law
#print axioms shared_prefix
#print axioms postprocess
end AspisRR.LazyContext
end
