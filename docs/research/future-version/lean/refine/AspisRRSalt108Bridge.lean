import AspisRRSalt108Joint

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt108
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74 AspisRR.RoundSalt68
attribute [local irreducible] sampleR callCode

/-- Identify the game before evaluating the installed call. -/
theorem installed_game (D : R3Data) (tape : RTape)
    (Pr : Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt74.genI nodeC D tape (RoundSalt107.campaign Pr) dec =
      VisitTrace.experiment dec (terminal nodeC) (RoundSalt107.game D tape Pr) := by
  unfold RoundSalt74.genI RoundSalt107.game
  rw [campaign_adv]

#print axioms installed_game
end AspisRR.RoundSalt108
end
