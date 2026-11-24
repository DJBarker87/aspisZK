import AspisRRSalt30Saved

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt30
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11

/-- The complete instrumented observation, including private events, replays from its log. -/
theorem genR3S'_replay {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    run (Round56.oracle (run H (RoundSalt28.genR3S' D tape C dec)))
        (RoundSalt28.genR3S' D tape C dec) =
      run H (RoundSalt28.genR3S' D tape C dec) := by
  exact Round37.replay_run _ H

#print axioms genR3S'_replay
end AspisRR.RoundSalt30
end
