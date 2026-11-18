import AspisRR146Modes

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- Direct operational definition, independent of the structural expansion.
MEMO checks ONLY own. On a miss it has exactly RENEW's behaviour. -/
def run (memo : Bool) (S : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) :
    Code I A O → Table I A → Nat → View I A (Option O)
  | .done o, _, _ => ([],some o)
  | .ask mode i k, own, j =>
    let hit := fun a => let r := run memo S H D u (k a) own (j+1)
                       ((i,a)::r.1,r.2)
    let renew := fun _ : Unit =>
      let a := if S i then H i else
        if memo then ((own i).or (D i)).getD (u j) else u j
      let r := run memo S H D u (k a) (put own i a) (j+1)
      ((i,a)::r.1,r.2)
    match mode with
    | .cache => match own i with | none => ([],none) | some a => hit a
    | .memo => match own i with | none => renew () | some a => hit a
    | .renew => renew ()

/-- Exact own-domain invariant; no prefix table occurs in this statement. -/
private theorem domain_put (seen : I → Prop) (own : Table I A)
    (dom : ∀ x, seen x ↔ own x ≠ none) (i : I) (a : A) :
    ∀ x, (x = i ∨ seen x) ↔ put own i a x ≠ none := by
  intro x; by_cases h : x = i <;> simp [put,h,dom]

theorem run_lower (memo : Bool) (S : I → Prop) (H : I → A) (D : Table I A)
    (u : Nat → A) (p : Code I A O) (seen : I → Prop) (own : Table I A) (j : Nat)
    (dom : ∀ x, seen x ↔ own x ≠ none) :
    run memo S H D u p own j = Core.run memo S H D u (lower p seen) own j := by
  induction p generalizing seen own j with
  | done o => rfl
  | ask mode i k ih =>
    cases mode with
    | cache =>
      cases hc : own i with
      | none => simp [run,lower,Core.run,hc]
      | some a => simp [run,lower,Core.run,hc,ih a seen own (j+1) dom]
    | renew =>
      simp only [run,lower,Core.run]
      rw [ih _ _ _ (j+1) (domain_put seen own dom i _)]
    | memo =>
      cases hc : own i with
      | none =>
        have hs : ¬seen i := by simpa [hc] using (dom i)
        simp only [run,hc,lower,hs,ite_false,Core.run]
        rw [ih _ _ _ (j+1) (domain_put seen own dom i _)]
      | some a =>
        have hs : seen i := (dom i).mpr (by simp [hc])
        simp [run,lower,Core.run,hc,hs,ih a seen own (j+1) dom]

/-- Every program, including invalid CACHE aborts, has the direct semantics. -/
theorem direct_fresh (S : I → Prop) (H : I → A) (D : Table I A)
    (u : Nat → A) (p : Code I A O) :
    fresh S H D u p = run false S H D u p (fun _ => none) 0 :=
  (run_lower false S H D u p (fun _ => False) (fun _ => none) 0 (by simp)).symm

theorem direct_cached (S : I → Prop) (H : I → A) (D : Table I A)
    (u : Nat → A) (p : Code I A O) :
    cached S H D u p = run true S H D u p (fun _ => none) 0 :=
  (run_lower true S H D u p (fun _ => False) (fun _ => none) 0 (by simp)).symm

#print axioms run_lower
#print axioms direct_fresh
#print axioms direct_cached
end AspisRR.Round146
