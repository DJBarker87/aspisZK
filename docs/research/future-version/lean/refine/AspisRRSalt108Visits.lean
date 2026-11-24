import AspisRRSalt108Bridge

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

theorem visits_eq {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    RoundSalt82.visits D tape C dec K = (run K (RoundSalt74.genI nodeC D tape C dec)).2.2.2 := rfl

#print axioms visits_eq
end AspisRR.RoundSalt108
end
