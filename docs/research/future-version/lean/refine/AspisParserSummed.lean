import AspisParserAdmission
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft
open AspisV8R19.DuplexFrames

/-- Exact all-input decomposition of the existing model parser.
The semantic condition is the model's own recursive operation, not a new
acceptance predicate or a hypothesis asserting its emitted refinement. -/
theorem parseSummed_some_iff (b : Bytes) (p : Parsed) :
    AspisOneTx.parseSummed b = some p ↔
      AspisOneTx.acceptsSummed b = true ∧ scan b ∧
      semanticRows 27 0 (slice b 48 6983) = some p.semantic ∧ p.wire = b := by
  unfold AspisOneTx.parseSummed
  by_cases hh : AspisOneTx.acceptsSummed b = true
  · have hf : AspisOneTx.acceptsSummed b ≠ false := by simp [hh]
    by_cases hs : scan b
    · simp only [hf, hs, not_true_eq_false, ↓reduceIte, Option.bind_some]
      cases hr : semanticRows 27 0 (slice b 48 6983) with
      | none => simp [hr]
      | some rs =>
        cases p
        simp [hh, hs, eq_comm, and_comm]
    · simp [hf, hs]
  · have hf : AspisOneTx.acceptsSummed b = false := Bool.eq_false_iff.mpr hh
    simp [hf,hh]

/-- All-input join of the emitted header and scan with the *model* semantic
operation. This isolates, but does not discharge, the remaining expansion /
Prefix.parse refinement. No source semantic success is asserted here. -/
theorem parseSummed_source_checks_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (proof : Slice U8) (p : Parsed) :
    AspisOneTx.parseSummed (modelBytes proof) = some p ↔
      verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ()) ∧
      verifier.candidate.canonical_scan proof = .ok (.Ok ()) ∧
      semanticRows 27 0 (slice (modelBytes proof) 48 6983) = some p.semantic ∧
      p.wire = modelBytes proof := by
  rw [parseSummed_some_iff]
  have hj := packed_header_scan_iff Contract_sliceArrayNe CodecFact_M31
    CodecFact_QM31 CodecFact_WideExact proof
  tauto

/-- Exact rejection counterpart of the mixed source/model join above.
The remaining semantic operation is explicitly still the model operation. -/
theorem parseSummed_source_checks_none_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (proof : Slice U8) :
    AspisOneTx.parseSummed (modelBytes proof) = none ↔
      verifier.candidate.one_tx.parse_packed_shape proof ≠ .ok (.Ok ()) ∨
      verifier.candidate.canonical_scan proof ≠ .ok (.Ok ()) ∨
      semanticRows 27 0 (slice (modelBytes proof) 48 6983) = none := by
  constructor
  · intro hn
    by_contra h
    push_neg at h
    obtain ⟨hh,hs,hr⟩ := h
    cases hm : semanticRows 27 0 (slice (modelBytes proof) 48 6983) with
    | none => exact hr hm
    | some rs =>
      have hp := (parseSummed_source_checks_iff Contract_sliceArrayNe CodecFact_M31
        CodecFact_QM31 CodecFact_WideExact proof ⟨modelBytes proof,rs⟩).mpr
        ⟨hh,hs,hm,rfl⟩
      rw [hn] at hp
      contradiction
  · intro h
    cases hp : AspisOneTx.parseSummed (modelBytes proof) with
    | none => rfl
    | some p =>
      obtain ⟨hh,hs,hr,_⟩ := (parseSummed_source_checks_iff Contract_sliceArrayNe
        CodecFact_M31 CodecFact_QM31 CodecFact_WideExact proof p).mp hp
      rcases h with hh' | hs' | hr'
      · exact False.elim (hh' hh)
      · exact False.elim (hs' hs)
      · rw [hr'] at hr; contradiction

#print axioms parseSummed_source_checks_none_iff
#print axioms parseSummed_some_iff
#print axioms parseSummed_source_checks_iff
end AspisRefine.Parser
