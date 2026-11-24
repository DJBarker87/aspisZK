import AspisRRSalt29Replay
import AspisRR180TreeClean

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt30
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt11 AspisRR.RoundSalt25

/-- Every leaf of an arbitrary finite tree is queried by its tree program. -/
theorem tree_leaf_issued (tag : Fin 256) (a : Nat → Bytes) (H : Bytes → State)
    (tree : Round176.HashTree) (u : Nat) (hu : u ∈ tree.leaves) :
    (a u, H (a u)) ∈ (eval H (programT tag a tree)).1 := by
  induction tree with
  | leaf i =>
    simp only [Round176.HashTree.leaves, List.mem_singleton] at hu
    subst u
    simp only [programT, eval, List.mem_singleton]
  | node l r il ir =>
    simp only [Round176.HashTree.leaves, List.mem_append] at hu
    simp only [programT, eval_bind, eval, List.mem_append]
    rcases hu with hl | hr
    · exact Or.inl (il hl)
    · exact Or.inr (Or.inl (ir hr))

#print axioms tree_leaf_issued
end AspisRR.RoundSalt30
end
