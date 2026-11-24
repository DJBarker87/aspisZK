import AspisRRSalt71Events
import AspisRRSalt68Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt72
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt50 AspisRR.RoundSalt61 AspisRR.RoundSalt64 AspisRR.RoundSalt65
open AspisRR.RoundSalt66 AspisRR.RoundSalt68 AspisRR.RoundSalt70

/-- Each installed stage list is independently well formed at the visit cache. -/
theorem visit_stage_lists {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (k : Nat) (y : Yc) (es : List SEvent)
    (he : es ∈ stageLists D tape v.history K 18 k y) :
    RoundSalt55.WellFormedTree nodeC v.publicInput v.history ⟨[], es, none⟩ := by
  induction k generalizing y with
  | zero => simp [stageLists] at he
  | succ k ih =>
    simp only [stageLists, List.mem_cons] at he
    rcases he with he | he
    · subst es
      exact visit_stage D tape C dec K v hv v.history.replies.length y
        (eval K (Round87.capture (midC D v.history.replies.length y))).2.2
        (stageId v.history.replies.length y) default v.publicInput
    · exact ih _ he

/-- Every recorded visit event belongs to a well-formed completed stage. -/
theorem visit_event_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (e : SEvent)
    (he : e ∈ v.call.privateRun.events) :
    ∃ es ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩,
      e ∈ es ∧ RoundSalt55.WellFormedTree nodeC v.publicInput v.history ⟨[], es, none⟩ := by
  rw [RoundSalt71.visit_events D tape C dec K v hv] at he
  obtain ⟨es, hs, he⟩ := List.mem_flatten.mp he
  exact ⟨es, hs, he, visit_stage_lists D tape C dec K v hv _ _ es hs⟩

#print axioms visit_stage_lists
#print axioms visit_event_stage
end AspisRR.RoundSalt72
end
