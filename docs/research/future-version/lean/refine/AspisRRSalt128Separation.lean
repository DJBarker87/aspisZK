import AspisRRSalt128Tree

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt128
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired PVSim.Round23 PVSim.Round23.Provenance
open AspisRR.RoundSalt46

/-- A leaf input and an internal node input have different first bytes. -/
theorem leaf_ne_nodeC (l : Leaf) (x y : State) : l.address ≠ nodeC x y := by
  simp [PVSim.Round23.leaf_exact, nodeC]

/-- Thus both swapped leaf addresses are disjoint from all internal nodes. -/
theorem leaf_nodes_unaffected (H : Bytes → State) (a b : Leaf) (leaf : Nat → Leaf) :
    ∀ n i, nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ a.address ∧
      nodeC (value nodeC leaf H n (2*i)) (value nodeC leaf H n (2*i+1)) ≠ b.address := by
  intro n i
  exact ⟨Ne.symm (leaf_ne_nodeC a _ _), Ne.symm (leaf_ne_nodeC b _ _)⟩

#print axioms leaf_ne_nodeC
#print axioms leaf_nodes_unaffected
end AspisRR.RoundSalt128
end
