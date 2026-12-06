import AspisRR163Views

set_option autoImplicit false
noncomputable section
namespace AspisRR.Round163
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance

/-- Publication updates only the returned result. -/
theorem carries_result (r : SRun) (result : Reply) (id : CommitmentId) :
    Round95.Carries {r with result := result} id ↔ Round95.Carries r id := Iff.rfl

theorem saved_result (r : SRun) (result : Reply) (t : Tree) (l : Leaf) :
    Round49.Saved {r with result := result} t l ↔ Round49.Saved r t l := Iff.rfl

theorem carried_save (σ : Leaf → Nat → State) (b : Leaf) (H : Bytes → State)
    (h : History) (agree : TableAgrees H h.table) (result : Reply) (id : CommitmentId)
    (carry : Round95.Carries {Round163Core.jointRun σ b 18 H Round155.fixedPublic with result := result} id) :
    ∃ root pos label, .save id root pos label ∈ Round47.trace Round155.fixedPublic h
      (Round47.replay Round155.fixedPublic h
        {Round163Core.jointRun σ b 18 H Round155.fixedPublic with result := result}) := by
  have same := Round163Core.joint_ids σ b H 18 Round155.fixedPublic id
    ((carries_result _ result id).mp carry)
  let l := Round163Core.indexedLeaf σ b 0 (H (Round163Core.indexedAddress σ b 0))
    (Round163Core.indexedValue σ b H 18 0)
  have saved0 := Round163Core.joint_saved σ b H 18 Round155.fixedPublic h agree 0 l
    (Round163Core.indexed_first σ b H _ 18)
  have saved := (saved_result _ result .C1 l).mpr saved0
  have trace := Round155.saved_trace Round155.fixedPublic h _ .C1 l saved
  refine ⟨l.root,l.position,l.label,?_⟩
  rw [same]
  exact trace

#print axioms carries_result
#print axioms saved_result
#print axioms carried_save
end AspisRR.Round163
end
