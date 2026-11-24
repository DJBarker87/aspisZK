import AspisRRSalt87SameStage

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt88
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt65 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.RoundSalt85

theorem appendShifted_append (es : List SEvent) (a b : List (List SEvent)) :
    appendShifted es (a ++ b) = appendShifted (appendShifted es a) b := by
  induction a generalizing es with
  | nil => rfl
  | cons s rest ih => simpa only [List.cons_append, appendShifted] using ih (es ++ s.map (shiftEvent es.length))

/-- An event selects a stage occurrence together with its actual preceding stages. -/
theorem indexed_occurrence (es : List SEvent) (stages : List (List SEvent))
    (i : Nat) (e : SEvent) (lower : es.length ≤ i)
    (hit : (appendShifted es stages)[i]? = some e) :
    ∃ pre stage post, stages = pre ++ stage :: post ∧
      let before := appendShifted es pre
      before.length ≤ i ∧ i < before.length + stage.length ∧
      (stage.map (shiftEvent before.length))[i - before.length]? = some e := by
  induction stages generalizing es with
  | nil =>
    simp only [appendShifted] at hit
    rw [List.getElem?_eq_none lower] at hit
    contradiction
  | cons stage rest ih =>
    by_cases h : i < es.length + stage.length
    · obtain ⟨after, eq⟩ := RoundSalt76.appendShifted_prefix
        (es ++ stage.map (shiftEvent es.length)) rest
      have localhit : (stage.map (shiftEvent es.length))[i - es.length]? = some e := by
        rw [appendShifted, eq, List.getElem?_append] at hit
        simp only [List.length_append, List.length_map] at hit
        rw [if_pos h, List.getElem?_append, if_neg (by omega : ¬ i < es.length)] at hit
        exact hit
      exact ⟨[], stage, rest, rfl, lower, h, localhit⟩
    · have lower' : (es ++ stage.map (shiftEvent es.length)).length ≤ i := by
        simp only [List.length_append, List.length_map]; omega
      obtain ⟨pre, s, post, eq, lo, hi, atEvent⟩ :=
        ih (es ++ stage.map (shiftEvent es.length)) lower' (by simpa only [appendShifted] using hit)
      refine ⟨stage :: pre, s, post, ?_, ?_⟩
      · simp only [List.cons_append, eq]
      · exact ⟨lo, hi, atEvent⟩

#print axioms appendShifted_append
#print axioms indexed_occurrence
end AspisRR.RoundSalt88
end
