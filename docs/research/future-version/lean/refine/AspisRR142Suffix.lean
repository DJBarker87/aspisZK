import AspisRR142Modes

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round142
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

def replay (D : Table I A) (log : List (I × A)) : Table I A :=
  log.foldl (fun t r => put t r.1 r.2) D

theorem replay_overlay (D : Table I A) (log : List (I × A)) (i : I) :
    replay D log i = (Round139.cache log i).or (D i) := by
  induction log generalizing D with
  | nil => rfl
  | cons r log ih =>
    simp only [replay,List.foldl_cons]
    change replay (put D r.1 r.2) log i = _
    rw [ih]
    have hn := ih (put (fun _ => none) r.1 r.2)
    change replay (put (fun _ => none) r.1 r.2) log i = _ at hn
    change _ = (replay (put (fun _ => none) r.1 r.2) log i).or (D i)
    rw [hn]
    cases h : Round139.cache log i <;> by_cases hi : i = r.1 <;>
      simp [h,put,hi]

/-- Any shared answer in the full fresh log is H, including CACHE reads.
The invariant says only that earlier shared honest answers were H. -/
theorem shared_answers (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O)
    (own : Table I A) (j : Nat)
    (inv : ∀ i a, S i → own i = some a → a = H i) :
    ∀ i a, (i,a) ∈ (fresh m S H D u p own j).1 → S i → a = H i := by
  induction p generalizing own j with
  | done o => simp [fresh,run]
  | ask x k ih =>
    cases hm : m j with
    | cache =>
      cases hc : own x with
      | none => simp [fresh,run,hm,hc]
      | some b =>
        intro i a hr hs
        simp only [fresh,run,hm,hc,List.mem_cons,Prod.mk.injEq] at hr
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
      simp only [fresh,run,hm,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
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
theorem full_log_completion (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O) :
    complete (Round139.cache (fresh m S H D u p (fun _ => none) 0).1) H =
      complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H := by
  funext i
  by_cases hs : S i
  · have same := shared_answers m S H D u p (fun _ => none) 0 (by simp) i
    have hc := replay_constant (fresh m S H D u p (fun _ => none) 0).1
      (fun _ => none) i (H i) (Or.inl rfl) (fun a h => same a h hs)
    change Round139.cache _ i = none ∨ Round139.cache _ i = some (H i) at hc
    rcases hc with hc | hc <;> simp [complete,Round139.freshCache,hs,hc]
  · simp [complete,Round139.freshCache,hs]

/-- No-PreAny also protects shared prefix entries: events conservatively
include shared RENEWs. CACHE can only refer to an earlier honest RENEW. -/
theorem prefix_untouched (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O) (own : Table I A) (j : Nat)
    (inv : ∀ i, own i ≠ none → D i = none)
    (np : ¬PreAny D m S H u p own j) :
    ∀ i a, (i,a) ∈ (fresh m S H D u p own j).1 → D i = none := by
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
        intro i a hr
        simp only [fresh,run,hm,hc,List.mem_cons,Prod.mk.injEq] at hr
        rcases hr with ⟨rfl,rfl⟩ | hr
        · exact inv i (by simp [hc])
        · exact ih b own (j+1) inv np' i a hr
    | renew =>
      have hd : D x = none := by
        by_contra h; exact np (by simp [PreAny,event,hm,h])
      let b := if S x then H x else u j
      have np' : ¬PreAny D m S H u (k b) (put own x b) (j+1) := by
        simpa [PreAny,event,hm,hd,b] using np
      have inv' : ∀ i, put own x b i ≠ none → D i = none := by
        intro i hi
        by_cases hx : i = x
        · simpa [hx] using hd
        · apply inv i; simpa [put,hx] using hi
      intro i a hr
      simp only [fresh,run,hm,Bool.false_eq_true,ite_false,List.mem_cons,Prod.mk.injEq] at hr
      rcases hr with ⟨rfl,rfl⟩ | hr
      · exact hd
      · exact ih b _ (j+1) inv' np' i a hr

private theorem replay_absent (log : List (I × A)) (D : Table I A)
    (i : I) (absent : ∀ a, (i,a) ∉ log) : replay D log i = D i := by
  induction log generalizing D with
  | nil => rfl
  | cons r log ih =>
    have hn : i ≠ r.1 := by intro h; exact absent r.2 (by simp [h])
    simpa [replay,List.foldl_cons,put,hn] using
      ih (put D r.1 r.2) (fun a h => absent a (by simp [h]))

/-- Exact suffix oracle: outside D1 it is complete freshCache H; inside D1
it retains D1's value. D1 need not be consistent with H. -/
theorem suffix_oracle (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (D : Table I A) (u : Nat → A) (p : Program I A O)
    (na : ¬Alias m S H u p (fun _ => none) 0)
    (np : ¬PreAny D m S H u p (fun _ => none) 0) (i : I) :
    complete (replay D (cached m S H D u p (fun _ => none) 0).1) H i =
      if D i = none then
        complete (Round139.freshCache S (fresh m S H D u p (fun _ => none) 0).1) H i
      else (D i).getD (H i) := by
  rw [hop12_point m S H D u p na np]
  by_cases hd : D i = none
  · simp only [hd,ite_true,complete,replay_overlay,Option.or_none]
    exact congrFun (full_log_completion m S H D u p) i
  · have untouched := prefix_untouched m S H D u p (fun _ => none) 0 (by simp) np
    have absent : ∀ a, (i,a) ∉ (fresh m S H D u p (fun _ => none) 0).1 :=
      fun a h => hd (untouched i a h)
    simp only [hd,ite_false,complete,replay_absent _ D i absent]

#print axioms replay_overlay
#print axioms shared_answers
#print axioms full_log_completion
#print axioms prefix_untouched
#print axioms suffix_oracle
end AspisRR.Round142
