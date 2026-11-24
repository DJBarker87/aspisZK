import AspisRRSalt82Visit

set_option autoImplicit false
noncomputable section
namespace AspisRR.RoundSalt83
open FS FS2 AspisV8PairedCommitment AspisR1
open AspisV8R19.DuplexFrames AspisV8R19.SourceDuplexStep
open AspisV8R19.MemoizedProgramLaw AspisV8R19.OracleProgramOps
open AspisRR.Repaired AspisRR.Operational AspisRR.VisitTrace
open PVSim.Round23 PVSim.Round23.Provenance OraclePortStoredExperimentC4
open AspisRR.Round196 AspisRR.RoundSalt3 AspisRR.RoundSalt8 AspisRR.RoundSalt11
open AspisRR.RoundSalt39 AspisRR.RoundSalt46 AspisRR.RoundSalt48 AspisRR.RoundSalt49
open AspisRR.RoundSalt61 AspisRR.RoundSalt70 AspisRR.RoundSalt74
open AspisRR.Round89 (cellCount)

/-- An indexed event outside the initial prefix belongs to a specific stage occurrence. -/
theorem indexed_stage (es : List SEvent) (stages : List (List SEvent))
    (i : Nat) (e : SEvent) (lower : es.length ≤ i)
    (hit : (appendShifted es stages)[i]? = some e) :
    ∃ stage ∈ stages, ∃ before after,
      appendShifted es stages = before ++ stage.map (shiftEvent before.length) ++ after ∧
      before.length ≤ i ∧ i < before.length + stage.length ∧
      (stage.map (shiftEvent before.length))[i - before.length]? = some e := by
  induction stages generalizing es with
  | nil =>
    simp only [appendShifted] at hit
    have hnone := List.getElem?_eq_none (l := es) (i := i) lower
    rw [hnone] at hit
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
      refine ⟨stage, by simp, es, after, ?_, lower, h, localhit⟩
      simpa only [appendShifted, List.append_assoc] using eq
    · have lower' : (es ++ stage.map (shiftEvent es.length)).length ≤ i := by
        simp only [List.length_append, List.length_map]; omega
      obtain ⟨s, mem, before, after, eq, lo, hi, atEvent⟩ :=
        ih (es ++ stage.map (shiftEvent es.length)) lower' (by simpa only [appendShifted] using hit)
      exact ⟨s, by simp [mem], before, after, by simpa only [appendShifted] using eq, lo, hi, atEvent⟩

#print axioms indexed_stage
end AspisRR.RoundSalt83
end
