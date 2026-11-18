import AspisRR147Hit

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round147
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round139 (Hidden touched freshCache programmed)
attribute [local instance] Classical.propDecidable
variable {I A O R Z : Type} [DecidableEq I]

/-- Event of the COMPLETE view: a suffix address is non-shared, present in
honest reads, and absent from the publication's determined domain. -/
def HiddenEvent (S : I → Prop) (det : Option O → I → Option A)
    (v : Round146.CompleteView I A R O Z) : Prop :=
  ∃ i a, (i,a) ∈ v.2.2.1 ∧ Hidden S det v.2.1.2 (freshCache S v.2.1.1) i

def Hit (S : I → Prop) (det : Option O → I → Option A) (H : I → A)
    (r : View I A (Option O)) (post : Program I A Z) : Prop :=
  touched (Hidden S det r.2 (freshCache S r.1)) (programmed det r.2 H) post

private theorem fold_none (log : List (I × A)) (own : Table I A) (i : I) :
    Round142.replay own log i = none ↔ own i = none ∧ ∀ a, (i,a) ∉ log := by
  induction log generalizing own with
  | nil => simp [Round142.replay]
  | cons x xs ih =>
    rw [show Round142.replay own (x::xs) = Round142.replay (put own x.1 x.2) xs from rfl,ih]
    by_cases h : i = x.1
    · subst i; simp only [put,ite_true,Option.some_ne_none,false_iff]
      intro h; exact h x.2 (by simp)
    · have ne : ∀ a : A, (i,a) ≠ x := fun a e => h (congrArg Prod.fst e)
      simp [put,h,ne]

theorem cache_domain (log : List (I × A)) (i : I) :
    Round139.cache log i ≠ none ↔ ∃ a, (i,a) ∈ log := by
  have h := fold_none log (fun _ => none) i
  change Round139.cache log i = none ↔ _ at h
  simpa using not_congr h

private theorem fresh_D (S : I → Prop) (H : I → A) (u : Nat → A)
    (p : Round146.Core.Code I A O) (own D E : Table I A) (j : Nat) :
    Round146.Core.fresh S H D u p own j = Round146.Core.fresh S H E u p own j := by
  induction p generalizing own j with
  | done o => rfl
  | ask m i k ih =>
    cases m with
    | renew =>
      simpa only [Round146.Core.fresh,Round146.Core.run,Bool.false_eq_true,ite_false] using
        congrArg (fun r : View I A (Option O) => ((i,if S i then H i else u j)::r.1,r.2))
          (ih _ (put own i (if S i then H i else u j)) (j+1))
    | cache =>
      cases hc : own i with
      | none => simp [Round146.Core.fresh,Round146.Core.run,hc]
      | some a =>
        simpa only [Round146.Core.fresh,Round146.Core.run,hc] using
          congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2)) (ih a own (j+1))

/-- For a genuine prefix, its table equals H on its entire domain.
Off PreAny, that domain is disjoint from non-shared honest reads, including
CACHE hits. Thus the fresh-game oracle is globally the completed fresh cache,
not merely equal up to a further prefix-hit exception. -/
theorem prefix_oracle (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Round146.Code I A O)
    (np : ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u p) :
    (fun i => if Round139.cache (eval H pre).1 i = none then
      complete (freshCache S (run S H u p).1) H i
      else (Round139.cache (eval H pre).1 i).getD (H i)) =
      complete (freshCache S (run S H u p).1) H := by
  let D := Round139.cache (eval H pre).1
  have agree : complete D H = H := by
    have h := Round143.eager_complete H pre (fun _ => none)
    have e := Round143.eager_replay H pre (fun _ => none)
    have ev := Round143.eager_eval H pre (fun _ => none)
    have empty : complete (fun _ : I => (none : Option A)) H = H := by rfl
    simpa only [e,ev,empty] using h
  have absent := Round146.Core.prefix_untouched S H D u (Round146.emptyCode p)
    (fun _ => none) 0 (by simp) np
  funext i
  by_cases hd : D i = none
  · simp only [show Round139.cache (eval H pre).1 = D from rfl,hd,ite_true]
  · have hc : freshCache S (run S H u p).1 i = none := by
      by_cases hs : S i
      · simp [freshCache,hs]
      · have hn : Round139.cache (run S H u p).1 i = none := by
          by_contra h
          obtain ⟨a,ha⟩ := (cache_domain _ i).mp h
          exact hd (absent i a (by
            simpa only [run,Round146.fresh,fresh_D S H u (Round146.emptyCode p)
              (fun _ => none) (fun _ => none) D 0] using ha) hs)
        simp [freshCache,hs,hn]
    have hv := congrFun agree i
    simpa only [show Round139.cache (eval H pre).1 = D from rfl,hd,ite_false,
      complete,hc,Option.getD_none] using hv

/-- Pointwise replacement on the SAME space. The Alias disjunct of first
 touch is absorbed by Bad, so no second Alias indicator is added. -/
theorem cached_hidden_le (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (cov : Coverage S det p H) :
    Round146.score (HiddenEvent S det) (Round146.cachedGame S H u pre p post) ≤
      (if Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2) then (1:ℚ) else 0) +
      Round146.score (fun _ : Unit => Round146.Bad S H u pre p) () := by
  by_cases bad : Round146.Bad S H u pre p
  · unfold Round146.score Round146.Core.score
    simp only [bad,ite_true]
    split_ifs <;> norm_num
  have na : ¬Round146.Alias S H u p := fun h => bad (Or.inl h)
  have np : ¬Round146.PreAny (Round139.cache (eval H pre).1) S H u p := fun h => bad (Or.inr h)
  have eq := Round146.Core.off_bad S H u pre (Round146.emptyCode p) post bad
  change Round146.cachedGame S H u pre p post = Round146.freshGame S H u pre p post at eq
  rw [eq]
  have fd := fresh_D S H u (Round146.emptyCode p) (fun _ => none)
    (Round139.cache (eval H pre).1) (fun _ => none) 0
  have oracle := prefix_oracle S H u pre p np
  have fg : Round146.freshGame S H u pre p post =
      (eval H pre,run S H u p,eval (complete (freshCache S (run S H u p).1) H)
        (post (run S H u p).2 (eval H pre).2)) := by
    simp only [Round146.freshGame,Round146.Core.freshGame,fd]
    change (eval H pre,run S H u p,eval _ _) = _
    rw [oracle]
  rw [fg]
  have first := first_touch_hit_alias S H det p cov u (post (run S H u p).2 (eval H pre).2)
  rcases first with same | hit | ha
  · unfold Round146.score Round146.Core.score HiddenEvent
    simp only [bad,ite_false,add_zero]
    by_cases h : Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2)
    · simp only [h,ite_true]; split_ifs <;> norm_num
    · have off : ¬HiddenEvent S det (eval H pre,run S H u p,
          eval (complete (freshCache S (run S H u p).1) H)
            (post (run S H u p).2 (eval H pre).2)) := by
        simpa only [HiddenEvent,same,Hit,Round141.touched_log] using h
      simpa only [HiddenEvent] using (show
        (if HiddenEvent S det (eval H pre,run S H u p,
          eval (complete (freshCache S (run S H u p).1) H)
            (post (run S H u p).2 (eval H pre).2)) then (1:ℚ) else 0) ≤
          (if Hit S det H (run S H u p) (post (run S H u p).2 (eval H pre).2) then 1 else 0)
        from by simp [off,h])
  · simp only [Hit] at hit
    simp [Round146.score,Round146.Core.score,hit,bad]
  · exact False.elim (na ha)

private theorem avg_mono {X : Type} [Fintype X] (f g : X → ℚ)
    (h : ∀ x, f x ≤ g x) : mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => h x)) (Nat.cast_nonneg _)
private theorem avg_add {X : Type} [Fintype X] (f g : X → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  simp [mean,Finset.sum_add_distrib,add_div]

/-- Strengthened event_transfer for this event. It uses exactly the accepted
retained law and off_bad proof behind event_transfer, before discarding the
safe-branch information. One union term, with no extra Alias mass. -/
theorem actual_hidden_transfer [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Round146.Code I A O)
    (post : Option O → R → Program I A Z) (det : Option O → I → Option A)
    (bound : Round146.Bounded n p) (valid : Round146.Valid p (fun _ => False))
    (cov : ∀ H, Coverage S det p H) :
    mean (fun H => Round146.score (HiddenEvent S det) (Round146.actual H pre p post)) ≤
      mean (fun H => mean (fun u : Fin n → A =>
        if Hit S det H (run S H (Round141.extend default u) p)
          (post (run S H (Round141.extend default u) p).2 (eval H pre).2) then (1:ℚ) else 0)) +
      mean (fun H => mean (fun u : Fin n → A =>
        Round146.score (fun _ : Unit => Round146.Bad S H (Round141.extend default u) pre p) ())) := by
  rw [Round146.retained_sampling S default n pre p post bound valid]
  have h := avg_mono _ _ (fun H => avg_mono _ _ (fun u : Fin n → A =>
    cached_hidden_le S H (Round141.extend default u) pre p post det (cov H)))
  simpa only [avg_add] using h

#print axioms cache_domain
#print axioms prefix_oracle
#print axioms cached_hidden_le
#print axioms actual_hidden_transfer
end AspisRR.Round147
