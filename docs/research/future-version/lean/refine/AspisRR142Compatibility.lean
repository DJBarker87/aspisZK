import AspisRR142Modes

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round142
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

private theorem overlay_put (own D : Table I A) (i : I) (a : A) :
    (fun x => (put own i a x).or (D x)) =
      put (fun x => (own x).or (D x)) i a := by
  funext x
  by_cases h : x = i <;> simp [put,h]

/-- The new consistent interpreter specializes to round139.cached exactly,
including full logs, shared precedence and every repeated renew cache hit. -/
theorem cached_renew_only (S : I → Prop) (H : I → A) (D own : Table I A)
    (u : Nat → A) (p : Program I A O) (j : Nat) :
    cached (fun _ => .renew) S H D u p own j =
      ((Round139.cached S H u p (fun i => (own i).or (D i)) j).1,
       some (Round139.cached S H u p (fun i => (own i).or (D i)) j).2) := by
  induction p generalizing own j with
  | done o => rfl
  | ask i k ih =>
    simp only [cached] at ih
    simp only [cached,run,Round139.cached,ite_true]
    rw [ih,overlay_put]

/-- Renew-only programs have exactly the accepted finite causal law; this is
an ALL-TESTS identity, so every round141 Hit score and bound transports. -/
theorem renew_sampling [Fintype A] [Nonempty A]
    (S : I → Prop) (H : I → A) (D : Table I A) (default : A)
    (n : Nat) (p : Program I A O) (bounded : Round141.Bounded n p)
    (test : View I A (Option O) → ℚ) :
    mean (fun v : Fin n → A => test
      (fresh (fun _ => .renew) S H D (Round141.extend default v) p (fun _ => none) 0)) =
    Round139.freshMean S H p (fun r => test (r.1,some r.2)) := by
  simp only [renew_only]
  exact Round141.finite_tape_law S H default n p bounded (fun r => test (r.1,some r.2))

/-- The literal round140 colliding tape, with its original Fin4 alphabet. -/
theorem round140_collision :
    Alias (fun _ => .renew) Round140.shared Round140.H (Round140.tape 0)
      Round140.honest (fun _ => none) 0 := by
  norm_num [Alias,event,Round140.honest,Round140.shared,Round140.tape,put]

#print axioms round140_collision
#print axioms cached_renew_only
#print axioms renew_sampling
end AspisRR.Round142
