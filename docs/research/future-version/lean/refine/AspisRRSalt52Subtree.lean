import AspisRRSalt51Root

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt52
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt49 AspisRR.RoundSalt50
open AspisRR.Round89 (cellCount)

/-- The root lookup of a generated subtree remains valid at its absolute index
when the subtree occurs as a contiguous segment of a larger event stream. -/
theorem subtree_root_absolute (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat)
    (before after : List SEvent) (offset : before.length = off) :
    (before ++ events node family id leaf K n i off ++ after)[off + cellCount n - 1]? =
      some (rootEvent node family id leaf K n i off) := by
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  simp only [List.getElem?_append, List.length_append, events_length, offset,
    show off + cellCount n - 1 < off + cellCount n by omega,
    show ¬ off + cellCount n - 1 < off by omega,
    show off + cellCount n - 1 - off < cellCount n by omega,
    show off + cellCount n - 1 - off = cellCount n - 1 by omega,
    ↓reduceIte, root_at_end]

#print axioms subtree_root_absolute
end AspisRR.RoundSalt52
end
