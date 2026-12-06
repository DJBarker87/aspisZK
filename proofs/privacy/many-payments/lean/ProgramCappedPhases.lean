import ProgramFuel

/-! Bounded phases for arbitrary Programs, with explicit abort-to-false.
The bounds hold on ALL answer branches; exactness uses only the reached
before/after query counts, with outside answers hard-wired in the rest. -/
set_option autoImplicit false
namespace ManySpend.FiniteTree
open HonestCall ManySpend.TraceFold PTOP.PrivacyGame.Chain
variable {Q A R S Pi : Type} [DecidableEq Q]

def mapResult (f : R → S) (p : Program Q A R) : Program Q A S :=
  p.bind (fun r => .done (f r))

theorem mapResult_bounded (n : Nat) (p : Program Q A R) (h : Bounded n p) (f : R → S) :
    Bounded n (mapResult f p) := by
  induction n generalizing p with
  | zero => cases p with
    | done r => trivial
    | ask q next => exact False.elim h
  | succ n ih => cases p with
    | done r => exact bounded_done _ _
    | ask q next => exact fun a => ih (next a) (h a)

def cappedAfter (Q2 : Nat) (after : Pi → R → Program Q A Bool) (p : Pi) :
    Option R → Program Q A Bool
  | none => .done false
  | some r => mapResult (fun b => b.getD false) (cap Q2 (after p r))

theorem cappedAfter_bounded (Q2 : Nat) (after : Pi → R → Program Q A Bool)
    (p : Pi) (r : Option R) : Bounded Q2 (cappedAfter Q2 after p r) := by
  cases r with
  | none => exact bounded_done _ _
  | some r => exact mapResult_bounded _ _ (cap_bounded _ _) _

def cappedTwoPhase (D : Finset Q) (outside : Q → A) (Q1 Q2 : Nat)
    (before : Program Q A R) (after : Pi → R → Program Q A Bool) :
    TwoPhase ↥D A Pi (Option R) Q1 Q2 :=
  twoPhase D outside (cap Q1 before) (cappedAfter Q2 after)
    (cap_bounded _ _) (cappedAfter_bounded Q2 after)

theorem cappedTwoPhase_exact (D : Finset Q) (outside H : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q) (Q1 Q2 : Nat)
    (before : Program Q A R) (after : Pi → R → Program Q A Bool) (p : Pi)
    (beforeWithin : queries H before ≤ Q1)
    (afterWithin : queries H (after p (evalProgram H before)) ≤ Q2) :
    let d := cappedTwoPhase D outside Q1 Q2 before after
    real (d.after p (real d.before (fun q => H q.val))) (fun q => H q.val) =
      evalProgram H (after p (evalProgram H before)) := by
  dsimp only [cappedTwoPhase]
  rw [twoPhase_joint D outside H agree,cap_exact H Q1 before beforeWithin]
  simp only [cappedAfter,mapResult,evalProgram_bind,cap_exact H Q2 _ afterWithin,evalProgram,Option.getD_some]

end ManySpend.FiniteTree
#print axioms ManySpend.FiniteTree.mapResult_bounded
#print axioms ManySpend.FiniteTree.cappedAfter_bounded
#print axioms ManySpend.FiniteTree.cappedTwoPhase_exact
