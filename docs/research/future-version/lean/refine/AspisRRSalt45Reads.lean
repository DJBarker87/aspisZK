import AspisRRSalt45Projection

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt45
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt35 AspisRR.RoundSalt44

/-- The consumer projection preserves every generated read at its node domain. -/
theorem default_tree_reads (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) (x : Public) :
    allReads x ((treeEvents 0x12 family id leaf K n i off).filterMap
      TreeEvent.toDefault |>.flatMap SEvent.erase) =
      (treeEvents 0x12 family id leaf K n i off).flatMap TreeEvent.reads := by
  apply projected_reads
  exact default_tree_projectable family id leaf K n i off

#print axioms default_tree_reads
end AspisRR.RoundSalt45
end
