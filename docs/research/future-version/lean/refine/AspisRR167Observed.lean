import AspisRR167Suffix

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round167
open FS FS2 AspisV8PairedCommitment
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- The complete suffix output is retained if no stopping input occurs.
At the stopping input, no answer or subsequent output is exposed. -/
def stopBefore (danger : I → Prop) : Program I A O → Program I A (Option O)
  | .done o => .done (some o)
  | .ask input next => if danger input then .done none
      else .ask input (fun answer => stopBefore danger (next answer))

theorem stopBefore_eval_eq (danger : I → Prop) (p : Program I A O)
    (H K : I → A) (agree : ∀ input, ¬ danger input → H input = K input) :
    eval H (stopBefore danger p) = eval K (stopBefore danger p) := by
  induction p with
  | done o => rfl
  | ask input next ih =>
    by_cases bad : danger input
    · simp only [stopBefore,if_pos bad,eval]
    · simp only [stopBefore,if_neg bad,eval,agree input bad]
      rw [ih (K input)]

/-- Every stopped observable has the same law, including termination output,
query order, repeated inputs and the answers from retained caches. -/
theorem stopBefore_lazyMean_eq [Fintype A] [Nonempty A]
    (danger : I → Prop) (p : Program I A O) (t u : Table I A)
    (agree : ∀ input, ¬ danger input → t input = u input)
    (score : View I A (Option O) → ℚ) :
    lazyMean (stopBefore danger p) t score = lazyMean (stopBefore danger p) u score := by
  induction p generalizing t u score with
  | done o => rfl
  | ask input next ih =>
    by_cases bad : danger input
    · simp only [stopBefore,if_pos bad,lazyMean]
    · simp only [stopBefore,if_neg bad,lazyMean]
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

/-- Honest-boundary blindness for EVERY stopped observable and EVERY suffix.
Fix the opened labels before forming its publication and p; hidden-dependent
honest writes are certified by their addresses, never by a suffix predicate. -/
theorem boundary_observation_blindness [Fintype A] [Nonempty A]
    (danger : I → Prop) (entries : List (I × A)) (base : Table I A)
    (shape : ∀ entry ∈ entries, danger entry.1) (p : Program I A O)
    (score : View I A (Option O) → ℚ) :
    lazyMean (stopBefore danger p) (cacheWrites entries base) score =
      lazyMean (stopBefore danger p) base score :=
  stopBefore_lazyMean_eq danger p _ _ (cacheWrites_safe danger entries base shape) score

#print axioms stopBefore_eval_eq
#print axioms stopBefore_lazyMean_eq
#print axioms boundary_observation_blindness
end AspisRR.Round167
end
