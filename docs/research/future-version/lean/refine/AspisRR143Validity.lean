import AspisRR143Bridge

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round143
open AspisV8R19.MemoizedProgramLaw AspisV8PairedCommitment AspisRR.Round142
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- The sufficient condition actually rules out CACHE misses for BOTH
interpreters, for every baseline, initial prefix table and tape. -/
theorem valid_success (memo : Bool) (m : Nat → Mode) (S : I → Prop)
    (H : I → A) (D : Table I A) (u : Nat → A) (p : Program I A O)
    (seen : I → Prop) (own : Table I A) (j : Nat)
    (valid : Valid m p seen j) (dom : ∀ i, seen i → own i ≠ none) :
    (run memo m S H D u p own j).2 ≠ none := by
  induction p generalizing seen own j with
  | done o => simp [run]
  | ask i k ih =>
    cases hm : m j with
    | cache =>
      have hv : seen i ∧ ∀ a, Valid m (k a) seen (j+1) := by simpa [Valid,hm] using valid
      cases hc : own i with
      | none => exact False.elim (dom i hv.1 hc)
      | some a => simpa [run,hm,hc] using ih a seen own (j+1) (hv.2 a) dom
    | renew =>
      have hv : ∀ a, Valid m (k a) (fun x => x = i ∨ seen x) (j+1) := by
        simpa [Valid,hm] using valid
      have hd (a : A) : ∀ x, x = i ∨ seen x → put own i a x ≠ none := by
        intro x hx; rcases hx with rfl | hx
        · simp [put]
        · by_cases h : x = i <;> simp [put,h,dom x hx]
      simpa only [run,hm] using ih _ _ _ (j+1) (hv _) (hd _)

#print axioms valid_success
end AspisRR.Round143
