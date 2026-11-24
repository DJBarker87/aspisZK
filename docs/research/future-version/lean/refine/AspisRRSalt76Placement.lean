import AspisRRSalt75Visit
import AspisRRSalt74Campaign

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt76
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74

theorem appendShifted_prefix (es : List SEvent) (stages : List (List SEvent)) :
    ∃ suffix, appendShifted es stages = es ++ suffix := by
  induction stages generalizing es with
  | nil => exact ⟨[], by simp [appendShifted]⟩
  | cons stage rest ih =>
    obtain ⟨suffix, hs⟩ := ih (es ++ stage.map (shiftEvent es.length))
    exact ⟨stage.map (shiftEvent es.length) ++ suffix, by simpa [appendShifted, List.append_assoc] using hs⟩

theorem appendShifted_placement (es : List SEvent) (stages : List (List SEvent))
    (stage : List SEvent) (mem : stage ∈ stages) :
    ∃ before after, appendShifted es stages =
      before ++ stage.map (shiftEvent before.length) ++ after := by
  induction stages generalizing es with
  | nil => simp at mem
  | cons first rest ih =>
    simp only [List.mem_cons] at mem
    rcases mem with rfl | mem
    · obtain ⟨suffix, hs⟩ := appendShifted_prefix (es ++ stage.map (shiftEvent es.length)) rest
      exact ⟨es, suffix, by simpa [appendShifted, List.append_assoc] using hs⟩
    · simpa only [appendShifted] using ih (es ++ first.map (shiftEvent es.length)) mem

-- The campaign expression requires a larger elaboration recursion limit.
set_option maxRecDepth 4096 in
theorem visit_stage_placement {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (stage : List SEvent)
    (mem : stage ∈ stageLists D tape v.history K 18
      (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) :
    ∃ before after, v.call.privateRun.events =
      before ++ stage.map (shiftEvent before.length) ++ after := by
  rw [RoundSalt74.visit_events D tape C dec K v hv]
  exact appendShifted_placement [] _ stage mem

#print axioms appendShifted_prefix
#print axioms appendShifted_placement
#print axioms visit_stage_placement
end AspisRR.RoundSalt76
end
