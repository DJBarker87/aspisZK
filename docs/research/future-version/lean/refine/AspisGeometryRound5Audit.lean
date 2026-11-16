import AspisFinalTranscriptRows
import AspisFinalContextState
import AspisFinalCertificateRows
import AspisFinalClaimsContext
import AspisFinalMatchingRead
import AspisFinalClaimsRow

/-! Round-5 focused statement and trust audit. No acceptance theorem is asserted. -/
#check @AspisRefine.FinalRows.transcript_entry_exact
#print axioms AspisRefine.FinalRows.transcript_entry_exact
#check @AspisRefine.FinalRows.typedRows_final_entry
#print axioms AspisRefine.FinalRows.typedRows_final_entry
#check @AspisRefine.FinalRows.final_entry_exact
#print axioms AspisRefine.FinalRows.final_entry_exact
#check @AspisRefine.FinalRows.claims_payload_decode
#print axioms AspisRefine.FinalRows.claims_payload_decode
#check @AspisRefine.FinalRows.transcript_state32_of_entry
#print axioms AspisRefine.FinalRows.transcript_state32_of_entry
#check @AspisRefine.FinalRows.context_model_saved_state
#print axioms AspisRefine.FinalRows.context_model_saved_state
#check @AspisRefine.FinalRows.context_queries_injective
#print axioms AspisRefine.FinalRows.context_queries_injective
#check @AspisRefine.FinalRows.certificate_slice_projection
#print axioms AspisRefine.FinalRows.certificate_slice_projection
#check @AspisRefine.FinalRows.context_certificate_decode
#print axioms AspisRefine.FinalRows.context_certificate_decode
#check @AspisRefine.FinalRows.absPublic_tag
#print axioms AspisRefine.FinalRows.absPublic_tag
#check @AspisRefine.FinalRows.context_aligned33
#print axioms AspisRefine.FinalRows.context_aligned33
#check @AspisRefine.FinalRows.context_claims_message
#print axioms AspisRefine.FinalRows.context_claims_message
#check @AspisRefine.FinalRows.matching_read_final
#print axioms AspisRefine.FinalRows.matching_read_final
#check @AspisRefine.FinalRows.context_matching_read_final
#print axioms AspisRefine.FinalRows.context_matching_read_final
#check @AspisRefine.FinalRows.context_claims_row
#print axioms AspisRefine.FinalRows.context_claims_row
