import AspisCodecParserFacts

namespace AspisRefine.Parser
open Aeneas Aeneas.Std AspisX1
open aspis_r1_cost_probe AspisR1.OraclePortCompactDraft

/-- All-input header/scan refinement with all codec propositions discharged.
Only the emitted slice/array comparison contract remains. -/
theorem packed_header_scan_iff_codec_closed
    (Contract_sliceArrayNe : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (proof : Slice U8) :
    (verifier.candidate.one_tx.parse_packed_shape proof = .ok (.Ok ()) ∧
      verifier.candidate.canonical_scan proof = .ok (.Ok ())) ↔
      AspisOneTx.acceptsSummed (modelBytes proof) = true ∧ scan (modelBytes proof) :=
  packed_header_scan_iff Contract_sliceArrayNe codecFact_M31_accepts
    codecFact_QM31_accepts_prefix codecFact_WideExact_accepts_exact proof

#print axioms packed_header_scan_iff_codec_closed
end AspisRefine.Parser
