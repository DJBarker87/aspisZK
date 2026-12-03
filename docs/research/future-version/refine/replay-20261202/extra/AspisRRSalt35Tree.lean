import AspisRRSalt35Events

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt35
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational
open PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt9 AspisRR.RoundSalt34
open AspisRR.Round89 (cellCount)

def treeValue (tag : Fin 256) (leaf : Nat → Leaf) (K : Bytes → State) : Nat → Nat → State
  | 0, i => K (leaf i).address
  | n+1, i => K (nodeAddrT tag (treeValue tag leaf K n (2*i))
      (treeValue tag leaf K n (2*i+1)))

def treeEvents (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) : Nat → Nat → Nat → List TreeEvent
  | 0, i, _ => [.leaf family (leaf i) (treeValue tag leaf K 0 i) false false
      (treeValue tag leaf K 0 i, [])]
  | n+1, i, off => treeEvents tag family id leaf K n (2*i) off ++
      treeEvents tag family id leaf K n (2*i+1) (off+cellCount n) ++
      [.node tag id family n i (off+cellCount n-1) (off+cellCount n+cellCount n-1)
        (treeValue tag leaf K n (2*i)) (treeValue tag leaf K n (2*i+1))
        (treeValue tag leaf K (n+1) i) false false (treeValue tag leaf K (n+1) i, [])]

/-- The generated read sequence and output agree with the recursive stage program. -/
theorem tree_replay (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    eval K (stageProgram tag (fun j => (leaf j).address) n i) =
      ((treeEvents tag family id leaf K n i off).flatMap TreeEvent.reads,
       treeValue tag leaf K n i) := by
  induction n generalizing i off with
  | zero => rfl
  | succ n ih =>
    simp only [stageProgram, eval_bind, ih (2*i) off, ih (2*i+1) (off+cellCount n), eval, treeEvents, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, TreeEvent.reads, treeValue,
      List.nil_append, List.append_nil, List.append_assoc]

#print axioms tree_replay
end AspisRR.RoundSalt35
end
