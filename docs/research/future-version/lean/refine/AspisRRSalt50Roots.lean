import AspisRRSalt49Stage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt50
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46 AspisRR.RoundSalt49
open AspisRR.Round89 (cellCount)

def rootEvent (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) : Nat → Nat → Nat → SEvent
  | 0, i, _ => .commit family (leaf i) (value node leaf K 0 i) false false
      (value node leaf K 0 i, [])
  | n+1, i, off => .buildNode id family n i (off+cellCount n-1)
      (off+cellCount n+cellCount n-1) (value node leaf K n (2*i))
      (value node leaf K n (2*i+1)) (value node leaf K (n+1) i)
      false false (value node leaf K (n+1) i, [])

theorem root_at_end (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (events node family id leaf K n i off)[cellCount n - 1]? =
      some (rootEvent node family id leaf K n i off) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [events, rootEvent, cellCount, List.getElem?_append,
      events_length, List.length_append, List.length_singleton]
    have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    simp only [show ¬ cellCount n + cellCount n + 1 - 1 < cellCount n + cellCount n by omega,
      ↓reduceIte, show cellCount n + cellCount n + 1 - 1 - (cellCount n + cellCount n) = 0 by omega,
      List.getElem?_cons_zero]

theorem child_roots (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (events node family id leaf K (n+1) i off)[cellCount n - 1]? =
      some (rootEvent node family id leaf K n (2*i) off) ∧
    (events node family id leaf K (n+1) i off)[cellCount n + cellCount n - 1]? =
      some (rootEvent node family id leaf K n (2*i+1) (off+cellCount n)) := by
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  constructor
  · simp only [events, List.getElem?_append, List.length_append, events_length,
      show cellCount n - 1 < cellCount n + cellCount n by omega,
      show cellCount n - 1 < cellCount n by omega, ↓reduceIte, root_at_end]
  · simp only [events, List.getElem?_append, List.length_append, events_length,
      show ¬ cellCount n + cellCount n - 1 < cellCount n by omega,
      show cellCount n + cellCount n - 1 < cellCount n + cellCount n by omega,
      ↓reduceIte, show cellCount n + cellCount n - 1 - cellCount n = cellCount n - 1 by omega,
      root_at_end]

#print axioms root_at_end
#print axioms child_roots
end AspisRR.RoundSalt50
end
