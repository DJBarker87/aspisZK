import AspisRRSalt92Consumer

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt92
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- Every observed node is covered by a valid marker-selected build. -/
theorem visit_node_consumer {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j : Nat) (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : v.call.privateRun.eventAt j = some (.buildNode id t level index le re left right answer p c o)) :
    ∃ (height : Nat) (b : Round50.TreeBuild height) (done : Nat) (root : State),
      b.root = root ∧ valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧
      b.event < done ∧ v.call.privateRun.eventAt done = some (.treeBuilt id t height b.event root) ∧
      NodeReceipt.mk 0 j id t level index left right ∈ b.nodes 0 id t 0 := by
  have atEvents : (appendShifted [] (RoundSalt82.visitStages D tape K v))[j]? =
      some (.buildNode id t level index le re left right answer p c o) := by
    rw [← RoundSalt82.visit_events D tape C dec K v hv]; exact hit
  obtain ⟨stage, mem, before, after, shape, lo, hi, localhit⟩ :=
    RoundSalt83.indexed_stage [] (RoundSalt82.visitStages D tape K v) j _ (by simp) atEvents
  have mem' := mem
  unfold RoundSalt82.visitStages at mem'
  obtain ⟨y,mid,id',root,eq,rooted⟩ := RoundSalt79.stage_list_rooted D tape v.history K
    v.publicInput 18 _ _ stage mem'
  subst stage
  let leaf := stageLeaf D tape v.history v.history.replies.length y mid id' root K
  have ident := shifted_node_identity nodeC (famT (stageFamily y)) id' leaf K 18 before.length
    (j-before.length) id t level index le re left right answer p c o localhit
  rcases ident with ⟨hid, ht⟩
  subst id
  subst t
  let b := RoundSalt47.build nodeC leaf K 18 0 before.length
  have labels : ∀ i, (leaf i).label = K (leaf i).address :=
    fun i => (stage_leaf_metadata D tape v.history _ y mid id' root K i).2.2.2
  have receipt := RoundSalt91.shifted_node_in_build nodeC (famT (stageFamily y)) id' leaf K
    labels 18 before.length (j-before.length) id' (famT (stageFamily y)) level index le re
    left right answer p c o localhit
  have hevents : v.call.privateRun.events = before ++
      (completed nodeC (famT (stageFamily y)) id' leaf K 18).map (shiftEvent before.length) ++ after := by
    rw [RoundSalt82.visit_events D tape C dec K v hv]; exact shape
  have good : valid nodeC v.publicInput v.history v.call.privateRun id' (famT (stageFamily y)) root 0 b := by
    apply RoundSalt74.embedded_shifted_valid nodeC (famT (stageFamily y)) id' root leaf K
      v.publicInput v.history v.call.privateRun
    · exact stage_leaf_metadata D tape v.history _ y mid id' root K
    · exact RoundSalt75.visit_received D tape C dec K v hv
    · exact hevents
  have pos : 0 < cellCount 18 := by change 0 < cellCount (17+1); simp only [cellCount]; omega
  have bevent : b.event = before.length + (cellCount 18 - 1) := by
    dsimp [b]; rw [RoundSalt47.build_event]; omega
  have broot : b.root = root := by
    dsimp [b]; rw [RoundSalt47.build_root nodeC leaf K labels, rooted]
  refine ⟨18,b,before.length + cellCount 18,root,broot,good,?_,?_,?_⟩
  · rw [bevent]; omega
  · rw [bevent, SRun.eventAt, hevents, RoundSalt74.completed_shift]
    simp only [List.append_assoc, List.getElem?_append, List.length_append, events_length]
    simp
    exact rooted
  · simpa only [Nat.add_sub_of_le lo] using receipt

#print axioms visit_node_consumer
end AspisRR.RoundSalt92
end
