import AspisParserHeader
import AspisParserScan
namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- Source header success discharges the scan's complete-region length obligation. -/
theorem packed_header_length
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8)
    (h : verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ())) :
    proof.val.length = 55815 := by
  have ha := (parse_packed_shape_iff Contract_sliceArrayNe proof).mp h
  have hl := ((AspisOneTx.acceptsSummed_iff _).mp ha).1
  simpa [modelBytes] using hl

/-- All-input acceptance equivalence of the two actual source checks.
Header rejection short-circuits the need for a scan-domain assumption.
This does not claim semantic expansion, Prefix.parse, or full verifier refinement. -/
theorem packed_header_scan_iff
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (CodecFact_M31 : CodecFact_M31_accepts)
    (CodecFact_QM31 : CodecFact_QM31_accepts_prefix)
    (CodecFact_WideExact : CodecFact_WideExact_accepts_exact)
    (proof : Slice U8) :
    (verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ()) ∧
      verifier.candidate.canonical_scan proof = .ok (.Ok ())) ↔
      AspisOneTx.acceptsSummed (modelBytes proof) = true ∧ scan (modelBytes proof) := by
  constructor
  · rintro ⟨hh,hs⟩
    have hl := packed_header_length Contract_sliceArrayNe proof hh
    exact ⟨(parse_packed_shape_iff Contract_sliceArrayNe proof).mp hh,
      (canonical_scan_iff CodecFact_M31 CodecFact_QM31 CodecFact_WideExact proof hl).mp hs⟩
  · rintro ⟨hh,hs⟩
    have he := (parse_packed_shape_iff Contract_sliceArrayNe proof).mpr hh
    have hl := packed_header_length Contract_sliceArrayNe proof he
    exact ⟨he,(canonical_scan_iff CodecFact_M31 CodecFact_QM31 CodecFact_WideExact proof hl).mpr hs⟩

#print axioms packed_header_length
#print axioms packed_header_scan_iff
end AspisRefine.Parser
