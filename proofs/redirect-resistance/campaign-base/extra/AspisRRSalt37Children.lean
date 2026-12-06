import AspisRRSalt36Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt37
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt35 AspisRR.RoundSalt34 AspisRR.RoundSalt36
open AspisRR.Round89 (cellCount)

theorem child_roots (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (treeEvents tag family id leaf K (n+1) i off)[cellCount n - 1]? =
      some (rootEvent tag family id leaf K n (2*i) off) ∧
    (treeEvents tag family id leaf K (n+1) i off)[cellCount n + cellCount n - 1]? =
      some (rootEvent tag family id leaf K n (2*i+1) (off+cellCount n)) := by
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  constructor
  · simp only [treeEvents, List.getElem?_append, List.length_append, events_length,
      show cellCount n - 1 < cellCount n + cellCount n by omega,
      show cellCount n - 1 < cellCount n by omega, ↓reduceIte, root_at_end]
  · simp only [treeEvents, List.getElem?_append, List.length_append, events_length,
      show ¬ cellCount n + cellCount n - 1 < cellCount n by omega,
      show cellCount n + cellCount n - 1 < cellCount n + cellCount n by omega,
      ↓reduceIte, show cellCount n + cellCount n - 1 - cellCount n = cellCount n - 1 by omega,
      root_at_end]

#print axioms child_roots
end AspisRR.RoundSalt37
end
