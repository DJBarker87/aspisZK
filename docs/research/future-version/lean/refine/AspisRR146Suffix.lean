import AspisRR146Core

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Core
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode replay)
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

open AspisRR.Round145 (SharedAgree prefix_agrees)

/-- Any shared answer in the full fresh log is H, including CACHE reads.
The invariant says only that earlier shared honest answers were H. -/
theorem shared_answers (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Code I A O)
    (own : Table I A) (j : Nat)
    (inv : ∀ i a, S i → own i = some a → a = H i) :
    ∀ i a, (i,a) ∈ (fresh S H D u p own j).1 → S i → a = H i := by
  induction p generalizing own j with
  | done o => simp [fresh,run]
  | ask mode x k ih =>
    cases mode with
    | cache =>
      cases hc : own x with
      | none => simp [fresh,run,hc]
      | some b =>
        intro i a hr hs
        simp only [fresh,run,hc,List.mem_cons,Prod.mk.injEq] at hr
        rcases hr with ⟨rfl,rfl⟩ | hr
        · exact inv i a hs hc
        · exact ih b own (j+1) inv i a hr hs
    | renew =>
      let b := if S x then H x else u j
      have inv' : ∀ i a, S i → put own x b i = some a → a = H i := by
        intro i a hs he
        by_cases hi : i = x
        · subst i; simpa [put,b,hs] using he.symm
        · exact inv i a hs (by simpa [put,hi] using he)
      intro i a hr hs
      simp only [fresh,run,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | hr
      · simp [hs]
      · exact ih b _ (j+1) inv' i a hr hs

private theorem replay_constant (log : List (I × A)) (D : Table I A)
    (i : I) (a : A) (init : D i = none ∨ D i = some a)
    (same : ∀ b, (i,b) ∈ log → b = a) :
    replay D log i = none ∨ replay D log i = some a := by
  induction log generalizing D with
  | nil => exact init
  | cons r log ih =>
    apply ih (put D r.1 r.2)
    · by_cases h : i = r.1
      · right
        have hv := same r.2 (by simp [h])
        simp [put,h,hv]
      · simpa [put,h] using init
    · intro b hb; exact same b (by simp [hb])

/-- STOP5: replaying the FULL fresh log and the non-shared-only overlay
complete to the same H. No no-Alias or no-PreAny premise is needed. -/
theorem full_log_completion (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Code I A O) :
    complete (Round139.cache (fresh S H D u p (fun _ => none) 0).1) H =
      complete (Round139.freshCache S (fresh S H D u p (fun _ => none) 0).1) H := by
  funext i
  by_cases hs : S i
  · have same := shared_answers S H D u p (fun _ => none) 0 (by simp) i
    have hc := replay_constant (fresh S H D u p (fun _ => none) 0).1
      (fun _ => none) i (H i) (Or.inl rfl) (fun a h => same a h hs)
    change Round139.cache _ i = none ∨ Round139.cache _ i = some (H i) at hc
    rcases hc with hc | hc <;> simp [complete,Round139.freshCache,hs,hc]
  · simp [complete,Round139.freshCache,hs]

/-- Revised no-PreAny protects non-shared prefix entries. -/
theorem prefix_untouched (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Code I A O) (own : Table I A) (j : Nat)
    (inv : ∀ i, ¬S i → own i ≠ none → D i = none)
    (np : ¬PreAny D S H u p own j) :
    ∀ i a, (i,a) ∈ (fresh S H D u p own j).1 → ¬S i → D i = none := by
  induction p generalizing own j with
  | done o => simp [fresh,run]
  | ask mode x k ih =>
    cases mode with
    | cache =>
      cases hc : own x with
      | none => simp [fresh,run,hc]
      | some b =>
        have np' : ¬PreAny D S H u (k b) own (j+1) := by
          simpa [PreAny,event,hc] using np
        intro i a hr hs
        simp only [fresh,run,hc,List.mem_cons,Prod.mk.injEq] at hr
        rcases hr with ⟨rfl,rfl⟩ | hr
        · exact inv i hs (by simp [hc])
        · exact ih b own (j+1) inv np' i a hr hs
    | renew =>
      have hd : ¬S x → D x = none := by
        intro hs; by_contra h; exact np (by simp [PreAny,event,h,hs])
      let b := if S x then H x else u j
      have np' : ¬PreAny D S H u (k b) (put own x b) (j+1) := by
        exact fun h => np (by simp only [PreAny,event]; exact Or.inr h)
      have inv' : ∀ i, ¬S i → put own x b i ≠ none → D i = none := by
        intro i hs hi
        by_cases hx : i = x
        · simpa [hx] using hd (by simpa [hx] using hs)
        · apply inv i hs; simpa [put,hx] using hi
      intro i a hr hs
      simp only [fresh,run,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | hr
      · exact hd hs
      · exact ih b _ (j+1) inv' np' i a hr hs

private theorem replay_absent (log : List (I × A)) (D : Table I A)
    (i : I) (absent : ∀ a, (i,a) ∉ log) : replay D log i = D i := by
  induction log generalizing D with
  | nil => rfl
  | cons r log ih =>
    have hn : i ≠ r.1 := by intro h; exact absent r.2 (by simp [h])
    simpa [replay,List.foldl_cons,put,hn] using
      ih (put D r.1 r.2) (fun a h => absent a (by simp [h]))

/-- Repaired round142 suffix formula. Shared prefix entries are allowed to
be touched because their values already agree with H. -/
theorem suffix_oracle (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Code I A O)
    (agree : SharedAgree S H D)
    (na : ¬Alias S H u p (fun _ => none) 0)
    (np : ¬PreAny D S H u p (fun _ => none) 0) (i : I) :
    complete (replay D (cached S H D u p (fun _ => none) 0).1) H i =
      if D i = none then
        complete (Round139.freshCache S (fresh S H D u p (fun _ => none) 0).1) H i
      else (D i).getD (H i) := by
  rw [hop12_point S H D u p na np]
  by_cases hd : D i = none
  · simp only [hd,ite_true,complete,Round142.replay_overlay,Option.or_none]
    exact congrFun (full_log_completion S H D u p) i
  · by_cases hs : S i
    · have same := shared_answers S H D u p (fun _ => none) 0 (by simp) i
      have init : D i = none ∨ D i = some (H i) := by
        cases he : D i with
        | none => exact Or.inl rfl
        | some a => exact Or.inr (congrArg some (agree i a hs he))
      have hc := replay_constant (fresh S H D u p (fun _ => none) 0).1 D i
        (H i) init (fun a h => same a h hs)
      have dv : (D i).getD (H i) = H i := by
        rcases init with h | h <;> simp [h]
      rcases hc with h | h <;> simp [hd,complete,h,dv]
    · have untouched := prefix_untouched S H D u p (fun _ => none) 0 (by simp) np
      have absent : ∀ a, (i,a) ∉ (fresh S H D u p (fun _ => none) 0).1 :=
        fun a h => hd (untouched i a h hs)
      simp only [hd,ite_false,complete,replay_absent _ D i absent]

#print axioms prefix_agrees
#print axioms prefix_untouched
#print axioms suffix_oracle
end AspisRR.Round146.Core
