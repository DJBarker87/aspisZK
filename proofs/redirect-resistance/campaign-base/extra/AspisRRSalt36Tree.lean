import AspisRRSalt35Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt36
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt35 AspisRR.RoundSalt34
open AspisRR.Round89 (cellCount)

theorem events_length (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (treeEvents tag family id leaf K n i off).length = cellCount n := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih => simp only [treeEvents, List.length_append, List.length_singleton, ih, cellCount]

theorem child_indices (n off : Nat) :
    off ≤ off + cellCount n - 1 ∧
    off + cellCount n - 1 < off + cellCount n ∧
    off + cellCount n ≤ off + cellCount n + cellCount n - 1 ∧
    off + cellCount n + cellCount n - 1 < off + cellCount n + cellCount n := by
  have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
  omega

def rootEvent (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) : Nat → Nat → Nat → TreeEvent
  | 0, i, _ => .leaf family (leaf i) (treeValue tag leaf K 0 i) false false
      (treeValue tag leaf K 0 i, [])
  | n+1, i, off => .node tag id family n i (off+cellCount n-1)
      (off+cellCount n+cellCount n-1) (treeValue tag leaf K n (2*i))
      (treeValue tag leaf K n (2*i+1)) (treeValue tag leaf K (n+1) i)
      false false (treeValue tag leaf K (n+1) i, [])

theorem root_at_end (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    (treeEvents tag family id leaf K n i off)[cellCount n - 1]? =
      some (rootEvent tag family id leaf K n i off) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [treeEvents, rootEvent, cellCount, List.getElem?_append,
      events_length, List.length_append, List.length_singleton]
    have pos : 0 < cellCount n := by cases n <;> simp only [cellCount] <;> omega
    simp only [show ¬ cellCount n + cellCount n + 1 - 1 < cellCount n + cellCount n by omega,
      ↓reduceIte, show cellCount n + cellCount n + 1 - 1 - (cellCount n + cellCount n) = 0 by omega,
      List.getElem?_cons_zero]

def completedEvents (tag : Fin 256) (family marker : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) : List TreeEvent :=
  treeEvents tag family id leaf K n 0 0 ++
    [.built id marker n (cellCount n - 1) (treeValue tag leaf K n 0)]

theorem completed_replay (tag : Fin 256) (family marker : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) :
    eval K (stageProgram tag (fun j => (leaf j).address) n 0) =
      ((completedEvents tag family marker id leaf K n).flatMap TreeEvent.reads,
       treeValue tag leaf K n 0) := by
  rw [tree_replay tag family id leaf K n 0 0]
  simp only [completedEvents, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    TreeEvent.reads, List.append_nil]

theorem marker_at_end (tag : Fin 256) (family marker : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) :
    (completedEvents tag family marker id leaf K n)[cellCount n]? =
      some (.built id marker n (cellCount n - 1) (treeValue tag leaf K n 0)) := by
  simp [completedEvents, ← events_length tag family id leaf K n 0 0]

#print axioms events_length
#print axioms child_indices
#print axioms root_at_end
#print axioms completed_replay
#print axioms marker_at_end
end AspisRR.RoundSalt36
end
