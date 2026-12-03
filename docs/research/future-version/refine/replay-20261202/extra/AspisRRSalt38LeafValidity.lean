import AspisRRSalt37Children
import AspisRR50TreeCoverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt38
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.Round50 AspisRR.RoundSalt35

/-- Consumer validity requires the leaf's metadata even when its event is present. -/
theorem leaf_valid_metadata (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) (i j : Nat) (l : Leaf)
    (valid : (TreeBuild.leaf j l).valid x h r id t root i) :
    l.instanceId = id ∧ l.root = root ∧ l.position = i :=
  ⟨valid.1, valid.2.1, valid.2.2.1⟩

/-- Arbitrary generated leaves cannot all satisfy consumer validity at index zero. -/
theorem arbitrary_leaf_not_valid (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) (j : Nat) (base : Leaf) :
    ¬ (TreeBuild.leaf j { base with position := 1 }).valid x h r id t root 0 := by
  intro valid
  have pos := (leaf_valid_metadata x h r id t root 0 j _ valid).2.2
  simp at pos

/-- The same leaf is nevertheless emitted by the generalized tree at height zero. -/
theorem arbitrary_leaf_emitted (tag : Fin 256) (family : Tree) (id : CommitmentId)
    (base : Leaf) (K : Bytes → State) (off : Nat) :
    treeEvents tag family id (fun _ => { base with position := 1 }) K 0 0 off =
      [.leaf family { base with position := 1 }
        (K ({ base with position := 1 } : Leaf).address) false false
        (K ({ base with position := 1 } : Leaf).address, [])] := rfl

#print axioms leaf_valid_metadata
#print axioms arbitrary_leaf_not_valid
#print axioms arbitrary_leaf_emitted
end AspisRR.RoundSalt38
end
