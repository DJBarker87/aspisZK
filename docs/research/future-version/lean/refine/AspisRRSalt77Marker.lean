import AspisRRSalt76Validity

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt77
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

-- The campaign and indexed-tree expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
theorem visit_stage_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (mem : completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root K) K 18 ∈
        stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) :
    ∃ before after,
      v.call.privateRun.events = before ++
        (completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history m y c id root K) K 18).map
            (shiftEvent before.length) ++ after ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC (stageLeaf D tape v.history m y c id root K) K 18 0 before.length) ∧
      v.call.privateRun.eventAt (before.length + cellCount 18) =
        some (.treeBuilt id (famT (stageFamily y)) 18
          (before.length + (cellCount 18 - 1))
          (value nodeC (stageLeaf D tape v.history m y c id root K) K 18 0)) := by
  obtain ⟨before, after, shape, validTree⟩ :=
    RoundSalt76.visit_stage_valid D tape C dec K v hv m y c id root mem
  refine ⟨before, after, shape, validTree, ?_⟩
  rw [SRun.eventAt, shape, RoundSalt74.completed_shift]
  simp only [List.append_assoc, List.getElem?_append, List.length_append, events_length]
  simp

#print axioms visit_stage_marker
end AspisRR.RoundSalt77
end
