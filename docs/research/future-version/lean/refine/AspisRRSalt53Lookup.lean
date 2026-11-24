import AspisRRSalt51Root

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt53
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- The indexed root remains visible when its event block is embedded in a larger run. -/
theorem embedded_root (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i : Nat) (before after : List SEvent) :
    (before ++ events node family id leaf K n i before.length ++ after)[before.length + cellCount n - 1]? =
      some (rootEvent node family id leaf K n i before.length) := by
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  simp only [List.getElem?_append, List.length_append, events_length,
    show ¬ before.length + cellCount n - 1 < before.length by omega,
    show before.length + cellCount n - 1 - before.length = cellCount n - 1 by omega,
    show before.length + cellCount n - 1 < before.length + cellCount n by omega, ↓reduceIte, root_at_end]

#print axioms embedded_root
end AspisRR.RoundSalt53
end
