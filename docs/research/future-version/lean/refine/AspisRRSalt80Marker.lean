import AspisRRSalt79Root
import AspisRRSalt55Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt80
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

-- The campaign and indexed-tree expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
theorem visit_event_rooted {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (e : SEvent)
    (hit : e ∈ v.call.privateRun.events) :
    ∃ (y : Yc) (c : State) (id : CommitmentId) (root : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y c id root K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      stage ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩ ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      e ∈ stage.map (shiftEvent before.length) ∧
      value nodeC leaf K 18 0 = root ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC leaf K 18 0 before.length) := by
  have he : e ∈ appendShifted [] (stageLists D tape v.history K 18
      (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩) := by
    simpa only [RoundSalt74.visit_events D tape C dec K v hv] using hit
  rcases RoundSalt78.appendShifted_reverse [] _ e he with h | ⟨stage, hs, before, after, eq, hm⟩
  · simp at h
  · obtain ⟨y,c,id,root,rfl,rooted⟩ := RoundSalt79.stage_list_rooted D tape v.history K
      v.publicInput 18 _ _ stage hs
    have shape : v.call.privateRun.events = before ++
        (completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history v.history.replies.length y c id root K) K 18).map
            (shiftEvent before.length) ++ after := by
      simpa only [RoundSalt74.visit_events D tape C dec K v hv] using eq
    refine ⟨y,c,id,root,before,after,hs,shape,hm,rooted,?_⟩
    apply RoundSalt74.embedded_shifted_valid nodeC (famT (stageFamily y)) id root
      (stageLeaf D tape v.history v.history.replies.length y c id root K) K v.publicInput v.history v.call.privateRun
    · exact stage_leaf_metadata D tape v.history _ y c id root K
    · exact RoundSalt75.visit_received D tape C dec K v hv
    · exact shape

-- The campaign and indexed-tree expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
theorem visit_marker_rooted {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (id : CommitmentId) (t : Tree) (height rootEvent : Nat) (root : State)
    (hit : SEvent.treeBuilt id t height rootEvent root ∈ v.call.privateRun.events) :
    ∃ b : Round50.TreeBuild height, b.event = rootEvent ∧ b.root = root ∧
      valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b := by
  obtain ⟨y,c,id',root',before,after,mem,shape,hm,rooted,good⟩ :=
    visit_event_rooted D tape C dec K v hv _ hit
  have unique := RoundSalt78.shifted_marker_unique nodeC (famT (stageFamily y)) id'
    (stageLeaf D tape v.history v.history.replies.length y c id' root' K) K 18 before.length
    id t height rootEvent root hm
  obtain ⟨rfl,rfl,rfl,he,hr⟩ := unique
  subst rootEvent
  rw [rooted] at hr
  subst root
  let b := RoundSalt47.build nodeC
    (stageLeaf D tape v.history v.history.replies.length y c id root' K) K 18 0 before.length
  refine ⟨b, ?_, ?_, good⟩
  · dsimp [b]; rw [RoundSalt47.build_event]
    have pos : 0 < cellCount 18 := by change 0 < cellCount (17+1); simp only [cellCount]; omega
    omega
  · dsimp [b]
    rw [RoundSalt47.build_root nodeC _ K
      (fun i => (stage_leaf_metadata D tape v.history _ y c id root' K i).2.2.2), rooted]

#print axioms visit_marker_rooted
#print axioms visit_event_rooted
end AspisRR.RoundSalt80
end
