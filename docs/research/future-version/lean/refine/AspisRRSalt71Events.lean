import AspisRRSalt71Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt71
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt65
open AspisRR.RoundSalt66 AspisRR.RoundSalt68 AspisRR.RoundSalt70

attribute [local irreducible] stageLists installedCall

theorem visit_events {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) :
    v.call.privateRun.events =
      (stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩).flatten := by
  have e := congrArg (fun c : JointCall SRun => c.privateRun.events)
    (visit_call D tape C dec K v hv)
  simp only [callCodeI] at e
  exact e.trans (installed_events D tape v.publicInput v.history K 18
    (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩)

#print axioms visit_events
end AspisRR.RoundSalt71
end
