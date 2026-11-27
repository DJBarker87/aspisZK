import AspisRR145Transfer

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round146.Core
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
open AspisRR.Round142 (Mode replay)
attribute [local instance] Classical.propDecidable
inductive Code (I A O : Type) where
  | done (o : O)
  | ask (mode : Mode) (i : I) (k : A → Code I A O)
variable {I A O : Type} [DecidableEq I]

def Bounded : Nat → Code I A O → Prop
  | _, .done _ => True
  | 0, .ask _ _ _ => False
  | n+1, .ask _ _ k => ∀ a, Bounded n (k a)


def run [DecidableEq I] (memo : Bool) (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) :
    Code I A O → Table I A → Nat → View I A (Option O)
  | .done o, _, _ => ([],some o)
  | .ask mode i k, own, j =>
    match mode with
    | .cache => match own i with
      | none => ([],none)
      | some a => let r := run memo shared H D u (k a) own (j+1)
                  ((i,a)::r.1,r.2)
    | .renew =>
      let a := if shared i then H i else
        if memo then ((own i).or (D i)).getD (u j) else u j
      let r := run memo shared H D u (k a) (put own i a) (j+1)
      ((i,a)::r.1,r.2)

abbrev fresh [DecidableEq I] := @run I A O _ false
abbrev cached [DecidableEq I] := @run I A O _ true

/-- Revised events on the unchanged RENEW/CACHE interpreter. Only non-shared
RENEW asks raise either event. CACHE remains read-own-or-fail. -/
def event (test : Table I A → I → Prop) (S : I → Prop) (H : I → A) (u : Nat → A) :
    Code I A O → Table I A → Nat → Prop
  | .done _, _, _ => False
  | .ask mode i k, own, j =>
    match mode with
    | .cache => match own i with
      | none => False
      | some a => event test S H u (k a) own (j+1)
    | .renew => (¬S i ∧ test own i) ∨ event test S H u
        (k (if S i then H i else u j))
        (put own i (if S i then H i else u j)) (j+1)

def Alias := @event I A O _ (fun own i => own i ≠ none)
def PreAny (D : Table I A) := @event I A O _ (fun _ i => D i ≠ none)

/-- Generalized common-space induction; the two premises are exactly the
no-Alias and no-PreAny branches, with an arbitrary prior honest cache. -/
theorem cached_fresh_safe (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Code I A O) (own : Table I A) (j : Nat)
    (na : ¬Alias shared H u p own j)
    (np : ¬PreAny D shared H u p own j) :
    cached shared H D u p own j = fresh shared H D u p own j := by
  induction p generalizing own j with
  | done o => rfl
  | ask mode i k ih =>
    cases mode with
    | cache =>
      cases hc : own i with
      | none => simp [cached,fresh,run,hc]
      | some a =>
        have ha : ¬Alias shared H u (k a) own (j+1) := by
          simpa [Alias,event,hc] using na
        have hp : ¬PreAny D shared H u (k a) own (j+1) := by
          simpa [PreAny,event,hc] using np
        simp only [cached,fresh,run,hc]
        exact congrArg (fun r : View I A (Option O) => ((i,a)::r.1,r.2))
          (ih a own (j+1) ha hp)
    | renew =>
      have ho : ¬shared i → own i = none := by
        intro hs; by_contra h; exact na (by simp [Alias,event,h,hs])
      have hd : ¬shared i → D i = none := by
        intro hs; by_contra h; exact np (by simp [PreAny,event,h,hs])
      have ha : ¬Alias shared H u
          (k (if shared i then H i else u j))
          (put own i (if shared i then H i else u j)) (j+1) := by
        exact fun h => na (by simp only [Alias,event]; exact Or.inr h)
      have hp : ¬PreAny D shared H u
          (k (if shared i then H i else u j))
          (put own i (if shared i then H i else u j)) (j+1) := by
        exact fun h => np (by simp only [PreAny,event]; exact Or.inr h)
      have ans : (if shared i then H i else ((own i).or (D i)).getD (u j)) =
          (if shared i then H i else u j) := by
        by_cases hs : shared i
        · simp [hs]
        · simp [hs,ho hs,hd hs]
      simpa only [cached,fresh,run,Bool.false_eq_true,ite_true,ite_false,ans] using
        congrArg (fun r : View I A (Option O) =>
          ((i,if shared i then H i else u j)::r.1,r.2))
          (ih _ _ (j+1) ha hp)

theorem hop12_point (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Code I A O)
    (na : ¬Alias shared H u p (fun _ => none) 0)
    (np : ¬PreAny D shared H u p (fun _ => none) 0) :
    cached shared H D u p (fun _ => none) 0 =
      fresh shared H D u p (fun _ => none) 0 :=
  cached_fresh_safe shared H D u p _ 0 na np

#print axioms cached_fresh_safe
#print axioms hop12_point
end AspisRR.Round146.Core
