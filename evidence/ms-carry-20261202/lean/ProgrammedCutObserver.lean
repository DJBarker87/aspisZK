import ProgrammedFiniteCandidates
import ProgramCappedPhases
import ProgrammedSeen

/-! Concrete observer syntax for a selected call. The full prefix receipt is
retained. The reference suffix keeps its pre-call stores; coupling this suffix
to actual post-call stores is a separate identical-until-bad obligation. -/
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

abbrev Receipt := PRun Public Request Publication Q A Ctx
  (Cut Public Witness Request Publication Q A Ctx Store SimStore)
abbrev Observation := Bool × List (Seen Public Request Publication Q A Ctx)

/-- Only the raw selected observation is used to produce the released reply.
The before receipt and all future environment/provider programs are retained. -/
def after (d : Draw Secrets Q A Seed) (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool)
    (obs : Pi) (front : Receipt (Public := Public) (Witness := Witness) (Request := Request)
      (Publication := Publication) (Q := Q) (A := A) (Ctx := Ctx) (Store := Store) (SimStore := SimStore)) :
    Program Q A Bool :=
  match front.result with
  | .finished z => .done (test (z.1,visible (entries front.journal)))
  | .selected c r deliver next st ss i j o =>
    let reply := if RP.base.allowed c r then replyOf r obs else none
    (fold (pscheduled RP E (fun _ => .simulated) d
      (next (if deliver then some reply else none)) c st ss (i+1) j o) front.final).bind fun z =>
      .done (test (z.result.1,visible (entries front.journal) ++ [.called r] ++
        (if deliver then [.reply reply] else []) ++ visible (entries z.journal)))

/-- Full capped two-phase observer, constructed from the actual all-real seek
program and the actual all-simulated continuation. Budgets hold by construction;
endpoint preservation still requires the two path query bounds. -/
def observer (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) :=
  cappedTwoPhase D outside Q1 Q2 (prefixProgram RP E k d C c) (after RP E d replyOf test)

theorem observer_before (D : Finset Q) (outside : Q → A) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) :
    (observer RP E D outside Q1 Q2 k d C c replyOf test).before =
      prefixTree RP E D outside Q1 k d C c := rfl

/-- The after phase can run under a different (programmed) oracle. This is
exactly the two-oracle shape of G4, not a same-table joint-execution claim. -/
theorem observer_after (D : Finset Q) (outside H H' : Q → A)
    (agree : ∀ q, q ∉ D → outside q = H q)
    (agree' : ∀ q, q ∉ D → outside q = H' q) (Q1 Q2 k : Nat)
    (d : Draw Secrets Q A Seed) (C : Campaign Public Witness Request Publication Q A Ctx) (c : Ctx)
    (replyOf : Request → Pi → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Q) (A := A) (Ctx := Ctx) → Bool) (obs : Pi)
    (beforeWithin : queries H (prefixProgram RP E k d C c) ≤ Q1)
    (afterWithin : queries H' (after RP E d replyOf test obs
      (evalProgram H (prefixProgram RP E k d C c))) ≤ Q2) :
    let ob := observer RP E D outside Q1 Q2 k d C c replyOf test
    real (ob.after obs (real ob.before (fun q => H q.val))) (fun q => H' q.val) =
      evalProgram H' (after RP E d replyOf test obs
        ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial 0 0 0).runFrom
          H OracleState.empty)) := by
  dsimp only [observer,cappedTwoPhase]
  rw [twoPhase_before D outside H agree,cap_exact H Q1 _ beforeWithin]
  dsimp only [twoPhase]
  rw [compileOutside_run D outside H' agree']
  simp only [cappedAfter,mapResult,evalProgram_bind,cap_exact H' Q2 _ afterWithin,
    evalProgram,Option.getD_some]
  rw [prefixProgram,fold_run]

end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.observer_before
#print axioms ManySpend.CutObserver.observer_after
