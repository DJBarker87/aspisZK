import AspisRRSalt102Inventory

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt102
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisV8R19.OracleResampling
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt13 AspisRR.RoundSalt15 AspisRR.RoundSalt16 AspisRR.RoundSalt17
open AspisRR.RoundSalt46 AspisRR.RoundSalt74

/-- The duplicate event is bounded on the installed nodeC END trace. -/
theorem duplicate_target {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (distinct : Function.Injective seeds) (C : CampN n) (dec : LiteralByteProtocol.Decoder) :
    Round154.DuplicateTarget (genI nodeC D (tapeOf seeds) C dec)
      (Round160.duplicateEps (Fintype.card (DerivIndex n))) :=
  Round160.duplicate_target _ _ _ _ (fresh_inventory D seeds distinct C dec)

#print axioms duplicate_target
end AspisRR.RoundSalt102
end
