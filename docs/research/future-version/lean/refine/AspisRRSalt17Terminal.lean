import AspisRRSalt17Lazy
import AspisRR153Arms

/-! The terminal-preimage inclusion on genR3's own observation. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt17
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
open OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11
attribute [local instance] Classical.propDecidable

/-- Every semantic terminal preimage on the genR3 END trace implies the
same-instance hidden-label query on the terminal verifier's actual reads. -/
theorem genR3_terminal_inclusion {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (tape : RTape) (H : Bytes → State)
    (arm : Round56.Semantic dec (run H (genR3 D tape C dec))
      (fun p _ kind v id tree => Round64.PreimageAt dec (run H (genR3 D tape C dec)) p kind v id tree)) :
    ∃ id, Round133.HiddenLabelQuery (Round133.terminalReads dec (run H (genR3 D tape C dec)))
      (fun _ => Round133.honestFor (run H (genR3 D tape C dec)) id)
      (fun _ => Round132.shownFor (run H (genR3 D tape C dec)).2.2.2 id) :=
  Round133.semantic_preimage_included dec (run H (genR3 D tape C dec)) arm

#print axioms genR3_terminal_inclusion
end AspisRR.RoundSalt17
end
