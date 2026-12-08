import R2LAttemptCCoverageMinor
import R2LAttemptCEntries

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The full guard3 entry with its exact initialized finite search. Layout
refusal, constant-row activity, Boolean refusal and native failures stay distinct. -/
theorem guard3_round_guard3_finite (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) :
    prover.guard3.round_guard3 alpha = (do
      let masks ← aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1
      match masks with
      | .Err _ => ok false
      | .Ok active =>
        if (active[0]! &&& 1#u16) != 0#u16 then ok false else do
          let (accepted,_) ← coverageMinorModel alpha active 1272 zeroCoverageMatrix emptyCoverageBasis 0#usize true
          ok accepted) := by
  rw [guard3_round_guard3_spec]
  simp only [guard3_coverage_minor_spec platform]
  rfl

/-- Exact accepted path witnesses are extracted from the native computation.
The remaining scheduled-chart model bridge is a separate rank/coordinate task. -/
theorem guard3_success_iff (platform : I1.PlatformWord64)
    (alpha : Array aspis_core.field.QM31 10#usize) :
    prover.guard3.round_guard3 alpha = ok true ↔
      ∃ active matrix,
        aspis_statement.pool_v1.pair_forest_hiding.pool_v1_pair_forest_copy_active_row_masks_v1 = ok (.Ok active) ∧
        (active[0]! &&& 1#u16) = 0#u16 ∧
        coverageMinorModel alpha active 1272 zeroCoverageMatrix emptyCoverageBasis 0#usize true = ok (true,matrix) := by
  rw [guard3_round_guard3_finite platform]
  constructor
  · intro success
    obtain ⟨masks,hm,rest⟩ := I1.bind_returns _ _ _ success
    cases masks with
    | Err e => simp only [Result.ok.injEq, Bool.false_eq_true] at rest
    | Ok active =>
      by_cases low : (active[0]! &&& 1#u16) = 0#u16
      · simp only [low, bne_self_eq_false, Bool.false_eq_true, ite_false] at rest
        obtain ⟨pair,hpair,accepted⟩ := I1.bind_returns _ _ _ rest
        rcases pair with ⟨b,matrix⟩
        have hb : b = true := Result.ok_injective accepted
        subst b
        exact ⟨active,matrix,hm,low,hpair⟩
      · have reject : ((active[0]! &&& 1#u16) != 0#u16) = true := by
          simpa only [bne_iff_ne] using low
        change (if (active[0]! &&& 1#u16) != 0#u16 then ok false else do
          let (accepted1,_) ← coverageMinorModel alpha active 1272 zeroCoverageMatrix emptyCoverageBasis 0#usize true
          ok accepted1) = ok true at rest
        rw [if_pos reject] at rest
        cases Result.ok_injective rest
  · rintro ⟨active,matrix,hm,low,accepted⟩
    rw [hm,bind_ok]
    change (if (active[0]! &&& 1#u16) != 0#u16 then ok false else do
      let (accepted1,_) ← coverageMinorModel alpha active 1272 zeroCoverageMatrix emptyCoverageBasis 0#usize true
      ok accepted1) = ok true
    simp only [low, bne_self_eq_false, Bool.false_eq_true, ite_false]
    rw [accepted,bind_ok]
    rfl

#print axioms guard3_round_guard3_finite
#print axioms guard3_success_iff
end PTOP.R2L.C
end
