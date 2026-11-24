import AspisRRSalt77Stages

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt78
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

/-- Reverse membership through offset-aware concatenation. -/
theorem appendShifted_reverse (es : List SEvent) (stages : List (List SEvent)) (e : SEvent)
    (hit : e ∈ appendShifted es stages) :
    e ∈ es ∨ ∃ stage ∈ stages, ∃ before after,
      appendShifted es stages = before ++ stage.map (shiftEvent before.length) ++ after ∧
      e ∈ stage.map (shiftEvent before.length) := by
  induction stages generalizing es with
  | nil => exact Or.inl (by simpa [appendShifted] using hit)
  | cons stage rest ih =>
    have h := ih (es ++ stage.map (shiftEvent es.length)) (by simpa [appendShifted] using hit)
    rcases h with h | ⟨s, hs, before, after, eq, he⟩
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl h
      · obtain ⟨suffix, eq⟩ := RoundSalt76.appendShifted_prefix (es ++ stage.map (shiftEvent es.length)) rest
        exact Or.inr ⟨stage, by simp, es, suffix, by simpa [appendShifted, List.append_assoc] using eq, h⟩
    · exact Or.inr ⟨s, by simp [hs], before, after, by simpa [appendShifted] using eq, he⟩

attribute [local irreducible] stageLists completed stageLeaf genI

-- The nested visit and stage expressions require additional elaboration depth.
set_option maxRecDepth 4096 in
theorem visit_event_reverse {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (e : SEvent)
    (hit : e ∈ v.call.privateRun.events) :
    ∃ (y : Yc) (c : State) (id : CommitmentId) (root : State) (before after : List SEvent),
      let stage := completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y c id root K) K 18
      stage ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩ ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      e ∈ stage.map (shiftEvent before.length) := by
  have he : e ∈ appendShifted [] (stageLists D tape v.history K 18
      (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) := by
    simpa only [RoundSalt74.visit_events D tape C dec K v hv] using hit
  rcases appendShifted_reverse [] _ e he with h | ⟨stage, hs, before, after, eq, hm⟩
  · simp at h
  · obtain ⟨y,c,id,root,rfl⟩ := RoundSalt77.stage_list_shape D tape v.history K 18 _ _ stage hs
    exact ⟨y,c,id,root,before,after,hs, by simpa only [RoundSalt74.visit_events D tape C dec K v hv] using eq,hm⟩

#print axioms appendShifted_reverse
#print axioms visit_event_reverse
end AspisRR.RoundSalt78
end
