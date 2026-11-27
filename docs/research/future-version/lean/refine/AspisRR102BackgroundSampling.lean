import AspisRR102ReservedSampling

/-! Finite background pre-sampling without changing the memoized law. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round102
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I] [Fintype A] [Nonempty A]

def prefill : List I → Table I A → Program I A (Table I A)
  | [], t => .done t
  | i::is, t => .ask i (fun a => prefill is (put t i a))

private theorem put_cached (t : Table I A) (i : I) (a : A) (hit : t i = some a) :
    put t i a = t := by
  funext j
  by_cases h : j = i <;> simp_all [put]

/-- Integrating a background prefill leaves every original continuation
view test unchanged. The prefill log is analysis-only. -/
theorem prefill_law (is : List I) (p : Program I A O) (t : Table I A)
    (score : View I A O → ℚ) :
    lazyMean p t score = lazyMean (prefill is t) t
      (fun r => lazyMean p r.2 score) := by
  induction is generalizing t with
  | nil => rfl
  | cons i is ih =>
    simp only [prefill,lazyMean]
    cases hit : t i with
    | some a =>
      simp only [hit,put_cached t i a hit]
      exact ih t
    | none =>
      simp only [hit]
      rw [presample_cell p t i hit score]
      exact mean_congr (fun a => ih (put t i a))

/-- Every prefill result agrees with its original completed oracle. -/
theorem prefill_agrees (is : List I) (t : Table I A) (H : I → A) :
    let out := (eval (complete t H) (prefill is t)).2
    ∀ i a, out i = some a → a = complete t H i := by
  intro out
  induction is generalizing t with
  | nil =>
    intro i a hit
    exact (complete_cached t H i a hit).symm
  | cons j is ih =>
    simp only [prefill,eval] at *
    have same : complete (put t j (complete t H j)) H = complete t H := by
      funext i
      by_cases eq : i = j
      · subst i; simp [complete,put]
      · simp [complete,put,eq]
    have h := ih (put t j (complete t H j))
    rw [same] at h
    exact h

theorem prefill_present (is : List I) (t : Table I A) (H : I → A) :
    ∀ i ∈ is, (eval H (prefill is t)).2 i = some (H i) := by
  induction is generalizing t with
  | nil => simp
  | cons j is ih =>
    intro i mem
    simp only [prefill,eval]
    rcases List.mem_cons.mp mem with eq | mem
    · subst i
      have keep : ∀ (js : List I) (u : Table I A), u j = some (H j) →
          (eval H (prefill js u)).2 j = some (H j) := by
        intro js
        induction js with
        | nil => intros u hit; exact hit
        | cons k ks hk =>
          intro u hit
          apply hk
          by_cases eq : j = k <;> simp_all [put]
      exact keep is _ (by simp [put])
    · exact ih _ i mem

theorem prefill_outside (is : List I) (t : Table I A) (H : I → A)
    (i : I) (outside : i ∉ is) : (eval H (prefill is t)).2 i = t i := by
  induction is generalizing t with
  | nil => rfl
  | cons j is ih =>
    simp only [List.mem_cons,not_or] at outside
    simp only [prefill,eval]
    rw [ih _ outside.2]
    simp [put,outside.1]

theorem prefill_extension (is : List I) (t : Table I A) (H : I → A)
    (i : I) (a : A) (hit : t i = some a) :
    (eval (complete t H) (prefill is t)).2 i = some a := by
  by_cases mem : i ∈ is
  · rw [prefill_present is t (complete t H) i mem,complete_cached t H i a hit]
  · rw [prefill_outside is t (complete t H) i mem,hit]

#print axioms prefill_extension
#print axioms prefill_law
#print axioms prefill_agrees
#print axioms prefill_present
#print axioms prefill_outside
end AspisRR.Round102
end
