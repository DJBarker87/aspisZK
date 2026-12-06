import AspisRR146Prefix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Core
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode replay)
open AspisRR.Round143 (eager eager_complete eager_eval eager_replay)
attribute [local instance] Classical.propDecidable
variable {I A O R Z : Type} [DecidableEq I]

def overlay (own D : Table I A) : Table I A := fun i => (own i).or (D i)

private theorem overlay_put (own D : Table I A) (i : I) (a : A) :
    overlay (put own i a) D = put (overlay own D) i a := by
  funext x; by_cases h : x = i <;> simp [overlay,put,h]

/-- Exact equivalence of the cache-first sampling implementation and round142.
The invariant states only that prior shared answers equal the baseline. -/
theorem sample_cached (S : I → Prop) (H : I → A)
    (D own : Table I A) (u : Nat → A) (p : Code I A O) (j : Nat)
    (shared : ∀ i a, S i → overlay own D i = some a → a = H i) :
    sample S H (fun t => u (j+t)) p (overlay own D) own j =
      let r := cached S H D u p own j
      (r,replay (overlay own D) r.1) := by
  induction p generalizing own j with
  | done o => rfl
  | ask mode i k ih =>
    have shift : (fun t => u (j+(t+1))) = (fun t => u ((j+1)+t)) := by
      funext t; congr 1; omega
    cases mode with
    | cache =>
      cases hc : own i with
      | none => simp [sample,cached,run,hc,replay]
      | some a =>
        have hu : put (overlay own D) i a = overlay own D := by
          funext x; by_cases h : x = i <;> simp [put,overlay,h,hc]
        simpa only [sample,cached,run,hc,shift,replay,List.foldl_cons,hu] using
          congrArg (fun r : View I A (Option O) × Table I A =>
            (((i,a)::r.1.1,r.1.2),r.2)) (ih a own (j+1) shared)
    | renew =>
      let a := (overlay own D i).getD (if S i then H i else u j)
      have answer : a = if S i then H i else ((own i).or (D i)).getD (u j) := by
        by_cases hs : S i
        · cases hc : overlay own D i with
          | none => simp [a,hs,hc]
          | some b => simp [a,hs,hc,shared i b hs hc]
        · simp [a,overlay,hs]
      have inv : ∀ x b, S x → overlay (put own i a) D x = some b → b = H x := by
        intro x b hs hb
        rw [overlay_put] at hb
        by_cases hi : x = i
        · subst x
          have ha : a = H i := by simp [answer,hs]
          simpa [put,ha] using hb.symm
        · exact shared x b hs (by simpa [put,hi] using hb)
      have h := ih a (put own i a) (j+1) inv
      rw [overlay_put] at h
      simp only [sample,cached,run,Nat.add_zero,shift,ite_true,← answer]
      simpa only [replay,List.foldl_cons] using
        congrArg (fun r : View I A (Option O) × Table I A =>
          (((i,a)::r.1.1,r.1.2),r.2)) h

/-- The observer retains the complete prefix view. The suffix gets the
publication (including failure) and prefix state, and retains its own log. -/
abbrev CompleteView (I A R O Z : Type) :=
  View I A R × View I A (Option O) × View I A Z

def actual (H : I → A) (pre : Program I A R) (p : Code I A O)
    (post : Option O → R → Program I A Z) : CompleteView I A R O Z :=
  let r := eval H pre
  let h := eval H (erase p)
  (r,(h.1,some h.2),eval H (post (some h.2) r.2))

def cachedGame (S : I → Prop) (H : I → A) (u : Nat → A)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z) :
    CompleteView I A R O Z :=
  let r := eval H pre
  let D := Round139.cache r.1
  let h := cached S H D u p (fun _ => none) 0
  (r,h,eval (complete (replay D h.1) H) (post h.2 r.2))

/-- hop01: actual SAME-oracle prefix/honest/suffix equals independent uniform
baseline and honest tape, retaining all prefix answers. No bad-event premise. -/
theorem hop01 [Fintype I] [Fintype A] [Nonempty A]
    (S : I → Prop) (default : A) (n : Nat)
    (pre : Program I A R) (p : Code I A O) (post : Option O → R → Program I A Z)
    (bound : Bounded n p) (valid : Valid p (fun _ => False) 0)
    (test : CompleteView I A R O Z → ℚ) :
    mean (fun H => test (actual H pre p post)) =
      mean (fun H => mean (fun u : Fin n → A =>
        test (cachedGame S H (Round141.extend default u) pre p post))) := by
  have law := prefix_expectation S default n pre p bound (fun _ => none)
    (fun r => test (r.1,r.2.1,eval r.2.2 (post r.2.1.2 r.1.2)))
  have pl (H : I → A) := plain_modes H p (fun _ => False) (fun _ => none) 0 valid
    (by simp) (by simp)
  simp only [complete_empty,pl] at law
  rw [mean_comm] at law
  refine law.trans (mean_congr fun H => mean_congr fun u => ?_)
  have ec := eager_complete H pre (fun _ => none)
  have ee := eager_eval H pre (fun _ => none)
  have er := eager_replay H pre (fun _ => none)
  have ed : (eager H pre (fun _ => none)).2 = Round139.cache (eval H pre).1 := by
    rw [er,ee]; rfl
  have shared : ∀ i a, S i → overlay (fun _ => none)
      (Round139.cache (eval H pre).1) i = some a → a = H i := by
    intro i a _ ha
    have e := congrFun ec i
    rw [ed] at e
    change Round139.cache (eval H pre).1 i = some a at ha
    simpa [complete,ha] using e
  have sc := sample_cached S H (Round139.cache (eval H pre).1) (fun _ => none)
    (Round141.extend default u) p 0 shared
  have ov : overlay (fun _ => none) (Round139.cache (eval H pre).1) =
      Round139.cache (eval H pre).1 := by
    funext i; simp [overlay]
  rw [ov] at sc
  simpa only [pipeline,sampledView,ee,ed,complete_empty,Nat.zero_add,
    cachedGame] using congrArg
      (fun r : View I A (Option O) × Table I A =>
        test (eval H pre,r.1,eval (complete r.2 H) (post r.1.2 (eval H pre).2))) sc

#print axioms sample_cached
#print axioms hop01
end AspisRR.Round146.Core
