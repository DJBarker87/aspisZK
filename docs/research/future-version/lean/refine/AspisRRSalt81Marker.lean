import AspisRRSalt80Marker
import AspisRRSalt77Marker

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt81
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

attribute [local irreducible] stageLists completed stageLeaf genI

-- The nested campaign and indexed-tree expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
theorem visit_stage_ordered_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (stage : List SEvent)
    (mem : stage ∈ stageLists D tape v.history K 18
      (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩) :
    ∃ (id : CommitmentId) (t : Tree) (root : State) (b : Round50.TreeBuild 18) (done : Nat),
      b.root = root ∧ valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧
      b.event < done ∧ v.call.privateRun.eventAt done = some (.treeBuilt id t 18 b.event root) := by
  obtain ⟨y,c,id,root,eq,rooted⟩ := RoundSalt79.stage_list_rooted D tape v.history K
    v.publicInput 18 _ _ stage mem
  subst stage
  obtain ⟨before,after,shape,good,marker⟩ := RoundSalt77.visit_stage_marker D tape C dec K v hv
    v.history.replies.length y c id root mem
  let leaf := stageLeaf D tape v.history v.history.replies.length y c id root K
  let b := RoundSalt47.build nodeC leaf K 18 0 before.length
  have pos : 0 < cellCount 18 := by
    change 0 < cellCount (17+1)
    simp only [cellCount]
    omega
  have be : b.event = before.length + (cellCount 18 - 1) := by
    dsimp only [b]
    rw [RoundSalt47.build_event]
    omega
  have br : b.root = root := by
    dsimp only [b, leaf]
    rw [RoundSalt47.build_root nodeC _ K
      (fun i => (stage_leaf_metadata D tape v.history _ y c id root K i).2.2.2), rooted]
  refine ⟨id, famT (stageFamily y), root, b, before.length + cellCount 18, br, good, ?_, ?_⟩
  · rw [be]; omega
  · rw [be, ← rooted]
    exact marker

#print axioms visit_stage_ordered_marker
end AspisRR.RoundSalt81
end
