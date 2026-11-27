import AspisRR145Coupling

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round145
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode fresh cached run replay)
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- Structural prefix condition used by the suffix theorem: agreement only
on shared entries. Non-shared entries remain arbitrary. -/
def SharedAgree (S : I → Prop) (H : I → A) (D : Table I A) : Prop :=
  ∀ i a, S i → D i = some a → a = H i

/-- Any actual adaptive prefix cache agrees on ALL entries; in particular it
satisfies SharedAgree for every shared set. Uses round143's eager lemmas. -/
theorem prefix_agrees {R : Type} (S : I → Prop) (H : I → A)
    (pre : Program I A R) : SharedAgree S H (Round139.cache (eval H pre).1) := by
  have ec := Round143.eager_complete H pre (fun _ => none)
  have ee := Round143.eager_eval H pre (fun _ => none)
  have er := Round143.eager_replay H pre (fun _ => none)
  have ed : (Round143.eager H pre (fun _ => none)).2 = Round139.cache (eval H pre).1 := by
    rw [er,ee]; rfl
  intro i a _ ha
  have e := congrFun ec i
  rw [ed] at e
  simpa [complete,ha] using e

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

/-- Revised no-PreAny protects non-shared prefix entries. -/
theorem prefix_untouched (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O) (own : Table I A) (j : Nat)
    (inv : ∀ i, ¬S i → own i ≠ none → D i = none)
    (np : ¬PreAny D m S H u p own j) :
    ∀ i a, (i,a) ∈ (fresh m S H D u p own j).1 → ¬S i → D i = none := by
  induction p generalizing own j with
  | done o => simp [fresh,run]
  | ask x k ih =>
    cases hm : m j with
    | cache =>
      cases hc : own x with
      | none => simp [fresh,run,hm,hc]
      | some b =>
        have np' : ¬PreAny D m S H u (k b) own (j+1) := by
          simpa [PreAny,event,hm,hc] using np
        intro i a hr hs
        simp only [fresh,run,hm,hc,List.mem_cons,Prod.mk.injEq] at hr
        rcases hr with ⟨rfl,rfl⟩ | hr
        · exact inv i hs (by simp [hc])
        · exact ih b own (j+1) inv np' i a hr hs
    | renew =>
      have hd : ¬S x → D x = none := by
        intro hs; by_contra h; exact np (by simp [PreAny,event,hm,h,hs])
      let b := if S x then H x else u j
      have np' : ¬PreAny D m S H u (k b) (put own x b) (j+1) := by
        exact fun h => np (by simp only [PreAny,event,hm]; exact Or.inr h)
      have inv' : ∀ i, ¬S i → put own x b i ≠ none → D i = none := by
        intro i hs hi
        by_cases hx : i = x
        · simpa [hx] using hd (by simpa [hx] using hs)
        · apply inv i hs; simpa [put,hx] using hi
      intro i a hr hs
      simp only [fresh,run,hm,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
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
theorem suffix_oracle (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O)
    (agree : SharedAgree S H D)
    (na : ¬Alias m S H u p (fun _ => none) 0)
    (np : ¬PreAny D m S H u p (fun _ => none) 0) (i : I) :
    complete (replay D (cached m S H D u p (fun _ => none) 0).1) H i =
      if D i = none then
        complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H i
      else (D i).getD (H i) := by
  rw [hop12_point m S H D u p na np]
  by_cases hd : D i = none
  · simp only [hd,ite_true,complete,Round142.replay_overlay,Option.or_none]
    exact congrFun (Round142.full_log_completion m S H D u p) i
  · by_cases hs : S i
    · have same := Round142.shared_answers m S H D u p (fun _ => none) 0 (by simp) i
      have init : D i = none ∨ D i = some (H i) := by
        cases he : D i with
        | none => exact Or.inl rfl
        | some a => exact Or.inr (congrArg some (agree i a hs he))
      have hc := replay_constant (fresh m S H D u p (fun _ => none) 0).1 D i
        (H i) init (fun a h => same a h hs)
      have dv : (D i).getD (H i) = H i := by
        rcases init with h | h <;> simp [h]
      rcases hc with h | h <;> simp [hd,complete,h,dv]
    · have untouched := prefix_untouched m S H D u p (fun _ => none) 0 (by simp) np
      have absent : ∀ a, (i,a) ∉ (fresh m S H D u p (fun _ => none) 0).1 :=
        fun a h => hd (untouched i a h hs)
      simp only [hd,ite_false,complete,replay_absent _ D i absent]

#print axioms prefix_agrees
#print axioms prefix_untouched
#print axioms suffix_oracle
end AspisRR.Round145
