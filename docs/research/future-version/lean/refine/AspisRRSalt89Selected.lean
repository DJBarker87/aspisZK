import AspisRRSalt89Coverage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt89
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74

attribute [local irreducible] RoundSalt82.visitStages stageLists completed stageLeaf appendShifted

/-- The marker-selected build contains the observed commit and all its leaves have visit receipts. -/
theorem selected_build_leaf_coverage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (r : State),
      let leaf := stageLeaf D tape v.history v.history.replies.length y mid id r K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      let b := RoundSalt47.build nodeC leaf K 18 0 (appendShifted [] pre).length
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      (stage.map (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
        some (.treeBuilt l.instanceId family height rootEvent root) ∧
      (j,l) ∈ b.leaves ∧
      ∀ k q, (k,q) ∈ b.leaves → q.instanceId = id ∧ q.root = r ∧
        ∃ value p c o, v.call.privateRun.eventAt k = some (.commit (famT (stageFamily y)) q value p c o) ∧
          receivedAt nodeC v.publicInput v.history v.call.privateRun k q.address value = q.label := by
  obtain ⟨pre,post,y,mid,id,r,shape,marker,member⟩ :=
    RoundSalt88.visit_commit_in_marker_build D tape C dec K v hv j done t l value p c o family height rootEvent root hc hm
  refine ⟨pre,post,y,mid,id,r,shape,marker,member,?_⟩
  intro k q hq
  exact occurrence_leaf_receipt D tape C dec K v hv pre post y mid id r shape k q hq

#print axioms selected_build_leaf_coverage
end AspisRR.RoundSalt89
end
