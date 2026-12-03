import ProgrammedCutObserver

/-! The analytic observer used for item 5 is MASKED: its after program outputs
false, with no oracle read, unless the reached cut is SELECTED and the request
is ALLOWED. On such (RA) cuts it is literally the retained after program. This
is an analysis device only (the comparison holds for every two-phase observer):
on non-RA tables the native and simulated analytic values then coincide (both
false), matching the actual hybrids, which coincide there by the trivial-cut
identities. Nothing about the real or simulated campaign changes. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CutObserver
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.PrivacyGame.Chain
variable {Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable [Fintype A]
variable (RP : ProgProvider Secrets Public Witness Request Publication Q A Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Q A Ctx Seed)

/-- Reached and allowed. -/
def RA (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore)) : Bool :=
  match front.result with
  | .selected c r _ _ _ _ _ _ _ => decide (RP.base.allowed c r)
  | .finished _ => false

def afterRA (d : Draw Secrets Q A Seed) (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool)
    (obs : Pi) (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore)) :
    Program Q A Bool :=
  if RA RP front = true then after RP E d replyOf test obs front else .done false

def observerRA (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) :=
  cappedTwoPhase D outside Q1 Q2 (prefixProgram RP E k d C c) (afterRA RP E d replyOf test)

theorem compileOutside_congr {R : Type} (D : Finset Q) (outside : Q → A) (n : Nat)
    (p p' : Program Q A R) (e : p = p') (h : Bounded n p) (h' : Bounded n p') :
    compileOutside D outside n p h = compileOutside D outside n p' h' := by
  subst e; rfl

theorem real_compile_done {R : Type} (D : Finset Q) (outside : Q → A) (z : R) :
    ∀ (n : Nat) (h : Bounded n (Program.done z : Program Q A R)) (H : ↥D → A),
      real (compileOutside D outside n (.done z) h) H = z := by
  intro n
  induction n with
  | zero => intro h H; rfl
  | succ n ih => intro h H; exact ih (bounded_done n z) H

theorem observerRA_before (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) :
    (observerRA RP E D outside Q1 Q2 k d C c replyOf test).before =
      (observer RP E D outside Q1 Q2 k d C c replyOf test).before := rfl

theorem observerRA_after_ra (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) (obs : Pi)
    (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (ra : RA RP front = true) :
    (observerRA RP E D outside Q1 Q2 k d C c replyOf test).after obs (some front) =
      (observer RP E D outside Q1 Q2 k d C c replyOf test).after obs (some front) := by
  apply compileOutside_congr
  simp only [cappedAfter,afterRA,ra,if_true]

theorem observerRA_after_not (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) (obs : Pi)
    (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore))
    (ra : RA RP front = false) (H : ↥D → A) :
    real ((observerRA RP E D outside Q1 Q2 k d C c replyOf test).after obs (some front)) H = false := by
  have e : cappedAfter Q2 (afterRA RP E d replyOf test) obs (some front) = .done false := by
    simp only [cappedAfter,afterRA,ra,Bool.false_eq_true,if_false,cap,mapResult,Program.bind,Option.getD_some]
  change real (compileOutside D outside Q2 _ _) H = false
  rw [compileOutside_congr D outside Q2 _ _ e _ (bounded_done Q2 false)]
  exact real_compile_done D outside false Q2 _ H

theorem observerRA_after_none (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) (obs : Pi) (H : ↥D → A) :
    real ((observerRA RP E D outside Q1 Q2 k d C c replyOf test).after obs none) H = false := by
  change real (compileOutside D outside Q2 (cappedAfter Q2 _ obs none) _) H = false
  exact real_compile_done D outside false Q2 _ H

end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.observerRA_before
#print axioms ManySpend.CutObserver.observerRA_after_ra
#print axioms ManySpend.CutObserver.observerRA_after_not
#print axioms ManySpend.CutObserver.observerRA_after_none
