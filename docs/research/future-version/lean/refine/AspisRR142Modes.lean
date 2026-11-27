import AspisRR141JointEvidence

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round142
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleResampling
open AspisV8PairedCommitment
attribute [local instance] Classical.propDecidable
variable {I A O : Type}
inductive Mode | renew | cache deriving DecidableEq

/-- The schedule belongs to the code and is fixed before execution. Neither
answer continuations nor the tape can change it. CACHE discards its slot.
A missing honest-cache entry aborts, retaining the preceding complete log. -/
def run [DecidableEq I] (memo : Bool) (m : Nat → Mode)
    (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A) :
    Program I A O → Table I A → Nat → View I A (Option O)
  | .done o, _, _ => ([],some o)
  | .ask i k, own, j =>
    match m j with
    | .cache => match own i with
      | none => ([],none)
      | some a => let r := run memo m shared H D u (k a) own (j+1)
                  ((i,a)::r.1,r.2)
    | .renew =>
      let a := if shared i then H i else
        if memo then ((own i).or (D i)).getD (u j) else u j
      let r := run memo m shared H D u (k a) (put own i a) (j+1)
      ((i,a)::r.1,r.2)

abbrev fresh [DecidableEq I] := @run I A O _ false
abbrev cached [DecidableEq I] := @run I A O _ true

/-- Events are evaluated along the FRESH execution, including aborts.
The own table contains precisely earlier RENEW answers; CACHE never inserts.
Thus test=own.isSome detects exactly a pair of RENEW asks at one address;
test=D.isSome detects exactly a RENEW ask in the retained prefix domain.
Shared asks are included in these events (a conservative charge). -/
def event [DecidableEq I] (test : Table I A → I → Prop) (m : Nat → Mode)
    (shared : I → Prop) (H : I → A) (u : Nat → A) :
    Program I A O → Table I A → Nat → Prop
  | .done _, _, _ => False
  | .ask i k, own, j =>
    match m j with
    | .cache => match own i with
      | none => False
      | some a => event test m shared H u (k a) own (j+1)
    | .renew => test own i ∨ event test m shared H u
        (k (if shared i then H i else u j))
        (put own i (if shared i then H i else u j)) (j+1)

def Alias [DecidableEq I] := @event I A O _ (fun own i => own i ≠ none)
def PreAny [DecidableEq I] (D : Table I A) :=
  @event I A O _ (fun _ i => D i ≠ none)

/-- Generalized common-space induction; the two premises are exactly the
no-Alias and no-PreAny branches, with an arbitrary prior honest cache. -/
theorem cached_fresh_safe [DecidableEq I] (m : Nat → Mode)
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
      have ho : own i = none := by
        by_contra h; exact na (by simp [Alias,event,hm,h])
      have hd : D i = none := by
        by_contra h; exact np (by simp [PreAny,event,hm,h])
      have ha : ¬Alias m shared H u
          (k (if shared i then H i else u j))
          (put own i (if shared i then H i else u j)) (j+1) := by
        simpa [Alias,event,hm,ho] using na
      have hp : ¬PreAny D m shared H u
          (k (if shared i then H i else u j))
          (put own i (if shared i then H i else u j)) (j+1) := by
        simpa [PreAny,event,hm,hd] using np
      simpa [cached,fresh,run,hm,ho,hd] using
        congrArg (fun r : View I A (Option O) =>
          ((i,if shared i then H i else u j)::r.1,r.2))
          (ih _ _ (j+1) ha hp)

theorem hop12_point [DecidableEq I] (m : Nat → Mode)
    (shared : I → Prop) (H : I → A) (D : Table I A) (u : Nat → A)
    (p : Program I A O)
    (na : ¬Alias m shared H u p (fun _ => none) 0)
    (np : ¬PreAny D m shared H u p (fun _ => none) 0) :
    cached m shared H D u p (fun _ => none) 0 =
      fresh m shared H D u p (fun _ => none) 0 :=
  cached_fresh_safe m shared H D u p _ 0 na np

/-- Renew-only transport: full old logs/output, with explicit success tag.
All round141 theorems about these views therefore retain their statements. -/
theorem renew_only [DecidableEq I] (shared : I → Prop) (H : I → A)
    (D own : Table I A) (u : Nat → A) (p : Program I A O) (j : Nat) :
    fresh (fun _ => .renew) shared H D u p own j =
      ((Round139.fresh shared H u p j).1,some (Round139.fresh shared H u p j).2) := by
  induction p generalizing own j with
  | done o => rfl
  | ask i k ih => simp [fresh,run,Round139.fresh,ih]

#print axioms cached_fresh_safe
#print axioms hop12_point
#print axioms renew_only
end AspisRR.Round142
