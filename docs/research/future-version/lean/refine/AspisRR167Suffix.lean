import AspisRR166AdaptiveLaw

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round167
open AspisV8PairedCommitment
open FS FS2 AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable

variable {I A O : Type} [DecidableEq I]

/-- Stop BEFORE answering the first danger suffix input. The arbitrary
program parameter may contain adversary code and terminal verification. -/
def firstUnsafe (danger : I → Prop) : Program I A O → Program I A (Option I)
  | .done _ => .done none
  | .ask input next => if danger input then .done (some input)
      else .ask input (fun answer => firstUnsafe danger (next answer))

/-- Exact safe-prefix equality, including all retained answers. There is no
restriction on the suffix program or on which inputs it can issue. -/
theorem firstUnsafe_eval_eq (danger : I → Prop) (p : Program I A O)
    (H K : I → A) (agree : ∀ input, ¬ danger input → H input = K input) :
    eval H (firstUnsafe danger p) = eval K (firstUnsafe danger p) := by
  induction p with
  | done o => rfl
  | ask input next ih =>
    by_cases bad : danger input
    · simp only [firstUnsafe,if_pos bad,eval]
    · simp only [firstUnsafe,if_neg bad,eval,agree input bad]
      rw [ih (K input)]

/-- The stopped program detects exactly the original program's input event.
The danger input is selected before its oracle answer is used. -/
theorem firstUnsafe_hit (danger : I → Prop) (p : Program I A O) (H : I → A) :
    (eval H (firstUnsafe danger p)).2.isSome = true ↔
      ∃ input answer, (input,answer) ∈ (eval H p).1 ∧ danger input := by
  induction p with
  | done o => simp [firstUnsafe,eval]
  | ask input next ih =>
    by_cases bad : danger input
    · simp only [firstUnsafe,if_pos bad,eval,Option.isSome_some]
      exact ⟨fun _ => ⟨input,H input,by simp,bad⟩,fun _ => True.intro⟩
    · simp only [firstUnsafe,if_neg bad,eval]
      rw [ih]
      constructor
      · rintro ⟨i,a,mem,hit⟩
        exact ⟨i,a,List.mem_cons_of_mem _ mem,hit⟩
      · rintro ⟨i,a,mem,hit⟩
        rcases List.mem_cons.mp mem with eq | tail
        · cases eq; exact False.elim (bad hit)
        · exact ⟨i,a,tail,hit⟩

/-- The honest retained cache is represented as actual finite writes. -/
def cacheWrites (entries : List (I × A)) (base : Table I A) : Table I A :=
  entries.foldl (fun table entry => put table entry.1 entry.2) base

/-- A syntactic address certificate for HONEST writes, not the suffix.
Only addresses of writes are constrained; their answers may be arbitrary. -/
theorem cacheWrites_safe (danger : I → Prop) (entries : List (I × A))
    (base : Table I A) (shape : ∀ entry ∈ entries, danger entry.1)
    (input : I) (safe : ¬ danger input) : cacheWrites entries base input = base input := by
  induction entries generalizing base with
  | nil => rfl
  | cons entry entries ih =>
    have ne : input ≠ entry.1 := fun eq => safe (eq ▸ shape entry (by simp))
    change cacheWrites entries (put base entry.1 entry.2) input = base input
    rw [ih _ (fun entry mem => shape entry (by simp [mem]))]
    simp only [put,if_neg ne]

/-- Corrected blindness for a suffix boundary. Publication may depend on all
opened labels: fix them and the public data before choosing p. The private
cache may depend on hidden labels through certified danger write addresses
and arbitrary answers. It is invisible until such an address is issued. -/
theorem cache_suffix_blindness (danger : I → Prop) (entries : List (I × A))
    (base : Table I A) (shape : ∀ entry ∈ entries, danger entry.1)
    (p : Program I A O) (H : I → A) :
    eval (complete (cacheWrites entries base) H) (firstUnsafe danger p) =
      eval (complete base H) (firstUnsafe danger p) := by
  apply firstUnsafe_eval_eq
  intro input safe
  simp only [complete,cacheWrites_safe danger entries base shape input safe]

/-- The same safe-prefix equality holds for the lazy law, for every score.
Cached hits and fresh queries are both retained. -/
theorem firstUnsafe_lazyMean_eq [Fintype A] [Nonempty A]
    (danger : I → Prop) (p : Program I A O) (t u : Table I A)
    (agree : ∀ input, ¬ danger input → t input = u input)
    (score : View I A (Option I) → ℚ) :
    lazyMean (firstUnsafe danger p) t score =
      lazyMean (firstUnsafe danger p) u score := by
  induction p generalizing t u score with
  | done o => rfl
  | ask input next ih =>
    by_cases bad : danger input
    · simp only [firstUnsafe,if_pos bad,lazyMean]
    · simp only [firstUnsafe,if_neg bad,lazyMean]
      rw [← agree input bad]
      cases hit : t input with
      | some a => exact ih a t u agree _
      | none =>
        apply mean_congr
        intro a
        apply ih a
        intro j safe
        by_cases same : j = input
        · simp only [put,if_pos same]
        · simp only [put,if_neg same,agree j safe]

/-- The actual input event has exactly the stopped detector's law. -/
theorem firstUnsafe_detect_law [Fintype A] [Nonempty A]
    (danger : I → Prop) (p : Program I A O) (t : Table I A) :
    lazyMean p t (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean (firstUnsafe danger p) t (fun r => if r.2.isSome then (1:ℚ) else 0) := by
  induction p generalizing t with
  | done o => simp [firstUnsafe,lazyMean]
  | ask input next ih =>
    by_cases bad : danger input
    · have constant (a : A) (r : View I A O) :
          (if ∃ i v, (i,v) ∈ (input,a)::r.1 ∧ danger i then (1:ℚ) else 0) = 1 :=
          if_pos ⟨input,a,by simp,bad⟩
      simp only [firstUnsafe,if_pos bad,lazyMean,Option.isSome_some,ite_true,constant]
      cases hit : t input with
      | some a => exact lazyMean_const (next a) t 1
      | none => simp only [lazyMean_const,mean_const]
    · have dropHead (a : A) (r : View I A O) :
          (∃ i v, (i,v) ∈ (input,a)::r.1 ∧ danger i) ↔
            ∃ i v, (i,v) ∈ r.1 ∧ danger i := by
        constructor
        · rintro ⟨i,v,mem,hit⟩
          rcases List.mem_cons.mp mem with eq | tail
          · cases eq; exact False.elim (bad hit)
          · exact ⟨i,v,tail,hit⟩
        · rintro ⟨i,v,mem,hit⟩; exact ⟨i,v,by simp [mem],hit⟩
      simp only [firstUnsafe,if_neg bad,lazyMean,dropHead]
      cases hit : t input with
      | some a => exact ih a t
      | none => exact mean_congr (fun a => ih a (put t input a))

/-- Equality of first-bad probabilities from the honest write-address
certificate. No probability or suffix coverage premise is assumed. -/
theorem cache_first_bad_law [Fintype A] [Nonempty A]
    (danger : I → Prop) (entries : List (I × A)) (base : Table I A)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program I A O) :
    lazyMean p (cacheWrites entries base) (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) =
    lazyMean p base (fun r =>
      if ∃ input answer, (input,answer) ∈ r.1 ∧ danger input then (1:ℚ) else 0) := by
  rw [firstUnsafe_detect_law,firstUnsafe_detect_law]
  apply firstUnsafe_lazyMean_eq
  exact cacheWrites_safe danger entries base shape

#print axioms firstUnsafe_eval_eq
#print axioms firstUnsafe_hit
#print axioms cacheWrites_safe
#print axioms cache_suffix_blindness
#print axioms firstUnsafe_lazyMean_eq
#print axioms firstUnsafe_detect_law
#print axioms cache_first_bad_law
end AspisRR.Round167
end
