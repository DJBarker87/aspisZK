import AspisRRSalt107Joint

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

/-- Only the outer campaign call is expanded. -/
theorem campaign_adv (Pr : Program Bytes State Input) :
    (RoundSalt107.campaign Pr).toAdv 0 =
      .prove_h 0 (fun _ => Round188.advOf Pr) := rfl

#print axioms campaign_adv
end AspisRR.RoundSalt108
end
