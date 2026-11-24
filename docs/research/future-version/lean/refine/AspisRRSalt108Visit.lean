import AspisRRSalt108Visits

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
attribute [local irreducible] sampleR callCode RoundSalt74.genI RoundSalt107.game RoundSalt107.campaign

theorem visits_nonempty (D : R3Data) (tape : RTape) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    RoundSalt82.visits D tape (RoundSalt107.campaign Pr) dec K ≠ [] := by
  have e := (visits_eq D tape (RoundSalt107.campaign Pr) dec K).trans
    (congrArg (fun p => (run K p).2.2.2) (installed_game D tape Pr dec))
  intro h
  exact RoundSalt107.terminal_has_visit D tape dec K Pr (e.symm.trans h)

#print axioms visits_nonempty
end AspisRR.RoundSalt108
end
