import AspisRR142Modes

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round142
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- The ordered RENEW-address subsequence of the fresh execution. Errors stop
it at exactly the same point as the retained full log. -/
def renews (m : Nat → Mode) (S : I → Prop) (H : I → A) (u : Nat → A) :
    Program I A O → Table I A → Nat → List I
  | .done _, _, _ => []
  | .ask i k, own, j => match m j with
    | .cache => match own i with
      | none => []
      | some a => renews m S H u (k a) own (j+1)
    | .renew => i :: renews m S H u (k (if S i then H i else u j))
        (put own i (if S i then H i else u j)) (j+1)

private theorem put_domain (own : Table I A) (x i : I) (a : A) :
    put own x a i ≠ none ↔ i = x ∨ own i ≠ none := by
  by_cases h : i = x <;> simp [put,h]

theorem alias_characterization (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (u : Nat → A) (p : Program I A O) (own : Table I A) (j : Nat) :
    Alias m S H u p own j ↔
      (∃ i, i ∈ renews m S H u p own j ∧ own i ≠ none) ∨
        ¬(renews m S H u p own j).Nodup := by
  induction p generalizing own j with
  | done o => simp [Alias,event,renews]
  | ask x k ih =>
    cases hm : m j with
    | cache =>
      cases hc : own x with
      | none => simp [Alias,event,renews,hm,hc]
      | some a => simpa [Alias,event,renews,hm,hc] using ih a own (j+1)
    | renew =>
      simp only [Alias,event,renews,hm]
      rw [show event (fun own i => own i ≠ none) m S H u
        (k (if S x then H x else u j))
        (put own x (if S x then H x else u j)) (j+1) ↔ _ from ih _ _ (j+1)]
      generalize renews m S H u (k (if S x then H x else u j))
        (put own x (if S x then H x else u j)) (j+1) = ls
      simp only [List.mem_cons,List.nodup_cons,not_and_or,not_not,put_domain]
      aesop

theorem alias_pairs (m : Nat → Mode) (S : I → Prop) (H : I → A)
    (u : Nat → A) (p : Program I A O) :
    Alias m S H u p (fun _ => none) 0 ↔
      ¬(renews m S H u p (fun _ => none) 0).Nodup := by
  simp [alias_characterization]

theorem preany_characterization (D : Table I A) (m : Nat → Mode)
    (S : I → Prop) (H : I → A) (u : Nat → A) (p : Program I A O)
    (own : Table I A) (j : Nat) :
    PreAny D m S H u p own j ↔
      ∃ i, i ∈ renews m S H u p own j ∧ D i ≠ none := by
  induction p generalizing own j with
  | done o => simp [PreAny,event,renews]
  | ask x k ih =>
    cases hm : m j with
    | cache =>
      cases hc : own x with
      | none => simp [PreAny,event,renews,hm,hc]
      | some a => simpa [PreAny,event,renews,hm,hc] using ih a own (j+1)
    | renew =>
      simp only [PreAny,event,renews,hm]
      rw [show event (fun _ i => D i ≠ none) m S H u
        (k (if S x then H x else u j))
        (put own x (if S x then H x else u j)) (j+1) ↔ _ from ih _ _ (j+1)]
      simp only [List.mem_cons]
      aesop

#print axioms alias_characterization
#print axioms alias_pairs
#print axioms preany_characterization
end AspisRR.Round142
