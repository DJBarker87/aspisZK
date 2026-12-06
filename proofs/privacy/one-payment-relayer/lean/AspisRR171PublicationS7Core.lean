import AspisRR170TreeBoundary

/-! The collision argument on an abstract trace, before any concrete tree. -/
set_option autoImplicit false
noncomputable section
namespace AspisRR.Round171PublicationS7Core
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance
attribute [local instance] Classical.propDecidable

theorem leaf_ne_root (T : Trace SRun (Outcome × Bool))
    (H : Bytes → State) (iv : State) (Q : Nat) (a b : Bytes) (root : State)
    (leafIssued : (a,H a) ∈ (run H T).1)
    (rootIssued : (b,root) ∈ (run H T).1)
    (different : a ≠ b)
    (budget : firstReads emptyTable (eval H (erase T)).1 ≤ Q)
    (clean : ¬ Round56.Collision iv Q (run H T)) : H a ≠ root := by
  intro same
  have consistent : ∀ av ∈ (run H T).1, av.2 = H av.1 := by
    rw [congrArg Prod.fst (run_projection H T)]
    exact FS.eval_consistent H _
  have rootAt : root = H b := consistent _ rootIssued
  apply clean
  apply Round170.hashed_input_collision_included T iv Q H budget
  exact ⟨a,b,List.mem_map.mpr ⟨_,leafIssued,rfl⟩,
    List.mem_map.mpr ⟨_,rootIssued,rfl⟩,different,same.trans rootAt⟩

#print axioms leaf_ne_root
end AspisRR.Round171PublicationS7Core
end
