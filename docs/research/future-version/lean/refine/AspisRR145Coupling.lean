import AspisRR143Validity
import AspisRR144SharedObstruction

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round145
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode fresh cached run replay)
attribute [local instance] Classical.propDecidable
variable {I A O : Type} [DecidableEq I]

/-- Revised events on the unchanged RENEW/CACHE interpreter. Only non-shared
RENEW asks raise either event. CACHE remains read-own-or-fail. -/
def event (test : Table I A → I → Prop) (m : Nat → Mode)
    (S : I → Prop) (H : I → A) (u : Nat → A) :
    Program I A O → Table I A → Nat → Prop
  | .done _, _, _ => False
  | .ask i k, own, j =>
    match m j with
    | .cache => match own i with
      | none => False
      | some a => event test m S H u (k a) own (j+1)
    | .renew => (¬S i ∧ test own i) ∨ event test m S H u
        (k (if S i then H i else u j))
        (put own i (if S i then H i else u j)) (j+1)

def Alias := @event I A O _ (fun own i => own i ≠ none)
def PreAny (D : Table I A) := @event I A O _ (fun _ i => D i ≠ none)

/-- Generalized common-space induction; the two premises are exactly the
no-Alias and no-PreAny branches, with an arbitrary prior honest cache. -/
theorem cached_fresh_safe (m : Nat → Mode)
    (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Program I A O) (own : Table I A) (j : Nat)
    (na : ¬Alias m shared H u p own j)
    (np : ¬PreAny D m shared H u p own j) :
    cached m shared H D u p own j = fresh m shared H D u p own j := by
  induction p generalizing own j with
  | done o => rfl
  | ask i k ih =>
    cases hm : m j with
    | cache =>
      cases hc : own i with
      | none => simp [cached,fresh,run,hm,hc]
      | some a =>
        have ha : ¬Alias m shared H u (k a) own (j+1) := by
          simpa [Alias,event,hm,hc] using na
        have hp : ¬PreAny D m shared H u (k a) own (j+1) := by
          simpa [PreAny,event,hm,hc] using np
        simp only [cached,fresh,run,hm,hc]
        exact congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2))
          (ih a own (j+1) ha hp)
    | renew =>
      have ho : ¬shared i → own i = none := by
        intro hs; by_contra h; exact na (by simp [Alias,event,hm,h,hs])
      have hd : ¬shared i → D i = none := by
        intro hs; by_contra h; exact np (by simp [PreAny,event,hm,h,hs])
      have ha : ¬Alias m shared H u
          (k (if shared i then H i else u j))
          (put own i (if shared i then H i else u j)) (j+1) := by
        exact fun h => na (by simp only [Alias,event,hm]; exact Or.inr h)
      have hp : ¬PreAny D m shared H u
          (k (if shared i then H i else u j))
          (put own i (if shared i then H i else u j)) (j+1) := by
        exact fun h => np (by simp only [PreAny,event,hm]; exact Or.inr h)
      have ans : (if shared i then H i else ((own i).or (D i)).getD (u j)) =
          (if shared i then H i else u j) := by
        by_cases hs : shared i
        · simp [hs]
        · simp [hs,ho hs,hd hs]
      simpa only [cached,fresh,run,hm,Bool.false_eq_true,ite_true,ite_false,ans] using
        congrArg (fun r : View I A (Option O) =>
          ((i,if shared i then H i else u j)::r.1,r.2))
          (ih _ _ (j+1) ha hp)

theorem hop12_point (m : Nat → Mode)
    (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Program I A O)
    (na : ¬Alias m shared H u p (fun _ => none) 0)
    (np : ¬PreAny D m shared H u p (fun _ => none) 0) :
    cached m shared H D u p (fun _ => none) 0 =
      fresh m shared H D u p (fun _ => none) 0 :=
  cached_fresh_safe m shared H D u p _ 0 na np

#print axioms cached_fresh_safe
#print axioms hop12_point
end AspisRR.Round145
