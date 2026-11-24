import AspisRRSalt28Inventory
import AspisRR153Arms

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt28
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11

/-- The complete oracle log and public output agree with the value-level run. -/
theorem genR3S'_log_output {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State) :
    ((run H (genR3S' D tape C dec)).1, (run H (genR3S' D tape C dec)).2.1) =
    ((run H (genR3 D tape C dec)).1, (run H (genR3 D tape C dec)).2.1) := by
  rw [run_projection, run_projection, genR3S'_erasure]

/-- A terminal preimage implies a hidden-label query on the same observation. -/
theorem terminal_inclusion {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (tape : RTape) (H : Bytes → State)
    (arm : Round56.Semantic dec (run H (genR3S' D tape C dec))
      (fun p _ kind v id tree => Round64.PreimageAt dec (run H (genR3S' D tape C dec)) p kind v id tree)) :
    ∃ id, Round133.HiddenLabelQuery (Round133.terminalReads dec (run H (genR3S' D tape C dec)))
      (fun _ => Round133.honestFor (run H (genR3S' D tape C dec)) id)
      (fun _ => Round132.shownFor (run H (genR3S' D tape C dec)).2.2.2 id) :=
  Round133.semantic_preimage_included dec (run H (genR3S' D tape C dec)) arm

#print axioms genR3S'_log_output
#print axioms terminal_inclusion
end AspisRR.RoundSalt28
end
