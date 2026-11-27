import AspisCodecParserComposition
import AspisParserSummed
import AspisParserExpandValues

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- Codec hypotheses of the round-four mixed join are now discharged.
The semantic operation in this theorem is still the model operation. -/
theorem parseSummed_source_checks_codec_closed
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) (p : Parsed) :
    AspisOneTx.parseSummed (modelBytes proof) = some p ↔
      verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ()) ∧
      verifier.candidate.canonical_scan proof = .ok (.Ok ()) ∧
      semanticRows 27 0 (slice (modelBytes proof) 48 6983) = some p.semantic ∧
      p.wire = modelBytes proof :=
  parseSummed_source_checks_iff Contract_sliceArrayNe codecFact_M31_accepts
    codecFact_QM31_accepts_prefix codecFact_WideExact_accepts_exact proof p

theorem parseSummed_source_checks_none_codec_closed
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) :
    AspisOneTx.parseSummed (modelBytes proof) = none ↔
      verifier.candidate.one_tx.parse_packed_shape proof ≠ .ok (.Ok ()) ∨
      verifier.candidate.canonical_scan proof ≠ .ok (.Ok ()) ∨
      semanticRows 27 0 (slice (modelBytes proof) 48 6983) = none :=
  parseSummed_source_checks_none_iff Contract_sliceArrayNe codecFact_M31_accepts
    codecFact_QM31_accepts_prefix codecFact_WideExact_accepts_exact proof

#print axioms parseSummed_source_checks_codec_closed
#print axioms parseSummed_source_checks_none_codec_closed
end AspisRefine.Parser
