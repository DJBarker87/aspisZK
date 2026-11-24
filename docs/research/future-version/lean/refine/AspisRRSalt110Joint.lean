import AspisRRSalt108Satisfier
import AspisRRSalt102Duplicate
import AspisRRSalt103LabelLog

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt110
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt2 AspisRR.RoundSalt3 AspisRR.RoundSalt11
open AspisRR.RoundSalt46 AspisRR.RoundSalt74
attribute [local irreducible] sampleR callCode

/-- The existing visit-level satisfier also has the fresh-salt inventory and
its duplicate bound, on the same one-call installed experiment. -/
theorem joint_inventory (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    Function.Injective RoundSalt106.seeds ∧
    Round160.FreshSaltInventory
      (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds) (RoundSalt107.campaign Pr) dec)
      (Fintype.card (RoundSalt17.DerivIndex 1))
      (RoundSalt17.derivAddress D RoundSalt106.seeds) RoundSalt102.derivCoord ∧
    Round154.DuplicateTarget
      (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds) (RoundSalt107.campaign Pr) dec)
      (Round160.duplicateEps (Fintype.card (RoundSalt17.DerivIndex 1))) ∧
    ∃ v ∈ RoundSalt82.visits D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec K,
      RoundSalt82.visitStages D (tapeOf (n := 1) RoundSalt106.seeds) K v ≠ [] ∧
      TableAgrees K v.history.table ∧
      RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun := by
  obtain ⟨distinct, visit⟩ := RoundSalt108.joint D dec K Pr
  exact ⟨distinct, RoundSalt102.fresh_inventory D _ distinct _ dec,
    RoundSalt102.duplicate_target D _ distinct _ dec, visit⟩

#print axioms joint_inventory
end AspisRR.RoundSalt110
end
