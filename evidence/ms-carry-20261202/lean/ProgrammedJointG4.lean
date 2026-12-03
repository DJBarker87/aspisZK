import ProgrammedJointAfter

/-! The finite analytic G4 observer factors through the complete joint reply
and replay. The explicit path budgets are not yet campaign allocations. -/
noncomputable section
open Classical
set_option autoImplicit false
namespace ManySpend.CutObserver
open HonestCall HonestCall.Rev2 ManySpend.TraceFold ManySpend.FiniteTree ManySpend.CampaignSplice
open PTOP.PrivacyGame PTOP.PrivacyGame.Chain
open PTOP.AspisPrivacyCertificate39P PTOP.AspisPrivacyCertificate62 PTOP.ComposeTerminal31P
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
variable {Secrets Public Witness Request Publication Ctx Store SimStore Seed Sample SimSample Pi : Type}
variable (RP : ProgProvider Secrets Public Witness Request Publication Bytes State Ctx Store SimStore Seed Sample SimSample)
variable (E : Environment Public Witness Publication Bytes State Ctx Seed)

/-- No hidden simulator store appears in G4's continuation test. The full
outside-table agreement follows from patch coverage; it is not assumed for a
second unrelated oracle. -/
theorem g4_joint (D : Finset Bytes) (outside : Bytes → State) (Q1 Q2 k : Nat)
    (d : Draw Secrets Bytes State Seed) (C : Campaign Public Witness Request Publication Bytes State Ctx) (c : Ctx)
    (replyOf : Request → Observation31 (Pi × List (Bytes × State)) → Reply Publication)
    (test : Observation (Public := Public) (Request := Request) (Publication := Publication)
      (Q := Bytes) (A := State) (Ctx := Ctx) → Bool)
    (obs : Observation31 (Pi × List (Bytes × State))) (anchor : Bytes)
    (c' : Ctx) (r : Request) (deliver : Bool)
    (next : Option (Reply Publication) → Campaign Public Witness Request Publication Bytes State Ctx)
    (st : Store) (ss : SimStore) (j o : Nat)
    (reached : ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
      0 0 0).runFrom d.oracle OracleState.empty).result = .selected c' r deliver next st ss k j o)
    (agree : ∀ q, q ∉ D → outside q = d.oracle q)
    (cover : ∀ e ∈ outputReads62 obs, e.1 ∈ D)
    (beforeWithin : queries d.oracle (prefixProgram RP E k d C c) ≤ Q1)
    (afterWithin : queries (fun q => (det62 (fun q => q = anchor) obs q).getD (d.oracle q))
      (after RP E d replyOf test obs (evalProgram d.oracle (prefixProgram RP E k d C c))) ≤ Q2) :
    G4 (fun obs (q : D) => det62 (fun q => q = anchor) obs q.val)
      (observer RP E D outside Q1 Q2 k d C c replyOf test) ((fun q => d.oracle q.val),obs) =
    jointAfter RP E d test
      ((seek RP E (fun _ => .real) k d C c RP.base.initial RP.base.simInitial
        0 0 0).runFrom d.oracle OracleState.empty)
      (fun q => q = anchor) d.oracle (replyOf r obs,outputReads62 obs) := by
  let H' := fun q => (det62 (fun q => q = anchor) obs q).getD (d.oracle q)
  have outside' : ∀ q, q ∉ D → outside q = H' q := by
    intro q hq
    have hd : det62 (fun q => q = anchor) obs q = none :=
      detOfLog_none39.mpr (Or.inr (by
        intro e he eq
        exact hq (eq ▸ cover e he)))
    simpa only [H',hd,Option.getD_none] using agree q hq
  unfold G4
  change real ((observer RP E D outside Q1 Q2 k d C c replyOf test).after obs
    (real (observer RP E D outside Q1 Q2 k d C c replyOf test).before (fun q => d.oracle q.val)))
    (fun q => H' q.val) = _
  rw [observer_after RP E D outside d.oracle H' agree outside' Q1 Q2 k d C c replyOf test obs
    beforeWithin afterWithin]
  have equalityBinding : (fun a b : Bytes => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq Bytes) := Subsingleton.elim _ _
  rw [equalityBinding]
  exact congrArg (evalProgram H')
    (after_reply RP E d replyOf test obs _ c' r deliver next st ss k j o reached)

end ManySpend.CutObserver
end
#print axioms ManySpend.CutObserver.g4_joint
