import AspisRRSalt68Visit
import AspisRR132PreimageWindow

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt68
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46
open BinMerkle32Path

theorem nodeC_contains (children : Children) (slot : Fin 2) :
    Round56.SuppliedLabel (nodeC (children 0) (children 1)) (children slot) := by
  fin_cases slot
  · refine ⟨1, ?_, ?_⟩ <;> simp [nodeC, bytes_length]
  · refine ⟨34, ?_, ?_⟩ <;> simp [nodeC, bytes_length, List.drop_append]

#print axioms nodeC_contains
end AspisRR.RoundSalt68
end
