import AspisRRSalt67Bridge

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt67
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt66

theorem campaign_call (node : NodeAddress) (D : R3Data) (tape : RTape)
    (s : Fin 1) (x : Public) (h : History) (K : Bytes → State) :
    eval K (replyOnly (callCodeI node D tape s x h)) =
      eval K (replyOnly (RoundSalt61.callCode node D tape s x h)) := by
  have e := installed_reply node D tape x h K 18 (3 * nAttempts D tape h) ⟨0,0,0,[]⟩
  rw [plain_campaign] at e
  exact e

#print axioms campaign_call
end AspisRR.RoundSalt67
end
