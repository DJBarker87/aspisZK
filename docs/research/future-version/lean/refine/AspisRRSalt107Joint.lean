import AspisRRSalt106Witness

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt107
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt46
open AspisRR.RoundSalt74 AspisRR.RoundSalt68
attribute [local irreducible] sampleR callCode

def campaign (Pr : Program Bytes State Input) : CampN 1 :=
  .call (fun _ => .submit Pr)

def game (D : R3Data) (tape : RTape) (Pr : Program Bytes State Input) : Trace SRun Outcome :=
  VisitTrace.game (sampleR D.P D.acc tape) (callCode nodeC D tape)
    Round155.tape Round155.tape (.prove_h 0 (fun _ => Round188.advOf Pr))
    0 [] [] 0 Round168.Fixed.initial

theorem game_has_visit (D : R3Data) (tape : RTape) (K : Bytes → State)
    (Pr : Program Bytes State Input) : (run K (game D tape Pr)).2.2.2 ≠ [] :=
  RoundSalt106.game_has_visit (sampleR D.P D.acc tape) (callCode nodeC D tape) K Pr

/-- The terminal experiment preserves a visit in the named one-call game. -/
theorem terminal_has_visit (D : R3Data) (tape : RTape)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (Pr : Program Bytes State Input) :
    (run K (VisitTrace.experiment dec (terminal nodeC) (game D tape Pr))).2.2.2 ≠ [] :=
  RoundSalt106.experiment_has_visit dec (terminal nodeC) K (game D tape Pr)
    (game_has_visit D tape K Pr)

#print axioms game_has_visit
#print axioms terminal_has_visit
end AspisRR.RoundSalt107
end
