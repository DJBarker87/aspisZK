import AspisHonestCausalOracle
import AspisHonestCausalSchedule
import AspisHonestCausalSemantic
import AspisHonestCausalTranscript
import AspisHonestCertificate
import AspisHonestEncodingCanonical
import AspisHonestStoredAlignment
import AspisHonestStoredProof
import AspisHonestStoredRun

set_option pp.universes true
set_option pp.explicit false
set_option pp.fullNames true
set_option format.width 120

#check @AspisRefine.HonestCausalOracle.answers
#print axioms AspisRefine.HonestCausalOracle.answers
#check @AspisRefine.HonestCausalOracle.ordinary_trace
#print axioms AspisRefine.HonestCausalOracle.ordinary_trace
#check @AspisRefine.HonestCausalOracle.reached_address
#print axioms AspisRefine.HonestCausalOracle.reached_address
#check @AspisRefine.HonestCausalOracle.later_address
#print axioms AspisRefine.HonestCausalOracle.later_address
#check @AspisRefine.HonestCausalOracle.chronology
#print axioms AspisRefine.HonestCausalOracle.chronology
#check @AspisRefine.HonestCausalOracle.consistent
#print axioms AspisRefine.HonestCausalOracle.consistent
#check @AspisRefine.HonestCausalSchedule.proof_zero
#print axioms AspisRefine.HonestCausalSchedule.proof_zero
#check @AspisRefine.HonestCausalSchedule.proof_payload
#print axioms AspisRefine.HonestCausalSchedule.proof_payload
#check @AspisRefine.HonestCausalSchedule.derived_payload
#print axioms AspisRefine.HonestCausalSchedule.derived_payload
#check @AspisRefine.HonestCausalSchedule.query_literal
#print axioms AspisRefine.HonestCausalSchedule.query_literal
#check @AspisRefine.HonestCausalSchedule.query_value
#print axioms AspisRefine.HonestCausalSchedule.query_value
#check @AspisRefine.HonestCausalSchedule.payload_challenge
#print axioms AspisRefine.HonestCausalSchedule.payload_challenge
#check @AspisRefine.HonestCausalSemantic.prefix_rows
#print axioms AspisRefine.HonestCausalSemantic.prefix_rows
#check @AspisRefine.HonestCausalSemantic.read
#print axioms AspisRefine.HonestCausalSemantic.read
#check @AspisRefine.HonestCausalSemantic.selected_challenges_zero
#print axioms AspisRefine.HonestCausalSemantic.selected_challenges_zero
#check @AspisRefine.HonestCausalTranscript.transcript_entry
#print axioms AspisRefine.HonestCausalTranscript.transcript_entry
#check @AspisRefine.HonestCausalTranscript.sampler_challenge
#print axioms AspisRefine.HonestCausalTranscript.sampler_challenge
#check @AspisRefine.HonestCausalTranscript.entry
#print axioms AspisRefine.HonestCausalTranscript.entry
#check @AspisRefine.HonestCausalTranscript.program_result
#print axioms AspisRefine.HonestCausalTranscript.program_result
#check @AspisRefine.HonestCausalTranscript.forty_rows
#print axioms AspisRefine.HonestCausalTranscript.forty_rows
#check @AspisRefine.HonestCausalTranscript.semantic_entry
#print axioms AspisRefine.HonestCausalTranscript.semantic_entry
#check @AspisRefine.HonestCausalTranscript.query_entry
#print axioms AspisRefine.HonestCausalTranscript.query_entry
#check @AspisRefine.HonestCertificate.certificate_length
#print axioms AspisRefine.HonestCertificate.certificate_length
#check @AspisRefine.HonestCertificate.fixed_bytes
#print axioms AspisRefine.HonestCertificate.fixed_bytes
#check @AspisRefine.HonestCertificate.read
#print axioms AspisRefine.HonestCertificate.read
#check @AspisRefine.HonestCertificate.tail_decode
#print axioms AspisRefine.HonestCertificate.tail_decode
#check @AspisRefine.HonestCertificate.framed_payload
#print axioms AspisRefine.HonestCertificate.framed_payload
#check @AspisRefine.HonestCertificate.aligned
#print axioms AspisRefine.HonestCertificate.aligned
#check @AspisRefine.HonestCertificate.derived_decode
#print axioms AspisRefine.HonestCertificate.derived_decode
#check @AspisRefine.HonestEncodingCanonical.append
#print axioms AspisRefine.HonestEncodingCanonical.append
#check @AspisRefine.HonestEncodingCanonical.flatMap
#print axioms AspisRefine.HonestEncodingCanonical.flatMap
#check @AspisRefine.HonestEncodingCanonical.m31
#print axioms AspisRefine.HonestEncodingCanonical.m31
#check @AspisRefine.HonestEncodingCanonical.qm31
#print axioms AspisRefine.HonestEncodingCanonical.qm31
#check @AspisRefine.HonestEncodingCanonical.wide
#print axioms AspisRefine.HonestEncodingCanonical.wide
#check @AspisRefine.HonestEncodingCanonical.c1
#print axioms AspisRefine.HonestEncodingCanonical.c1
#check @AspisRefine.HonestEncodingCanonical.c2
#print axioms AspisRefine.HonestEncodingCanonical.c2
#check @AspisRefine.HonestEncodingCanonical.folded
#print axioms AspisRefine.HonestEncodingCanonical.folded
#check @AspisRefine.HonestEncodingCanonical.packed
#print axioms AspisRefine.HonestEncodingCanonical.packed
#check @AspisRefine.HonestStoredAlignment.semantic_erasure
#print axioms AspisRefine.HonestStoredAlignment.semantic_erasure
#check @AspisRefine.HonestStoredAlignment.aligned_core
#print axioms AspisRefine.HonestStoredAlignment.aligned_core
#check @AspisRefine.HonestStoredAlignment.erased_take
#print axioms AspisRefine.HonestStoredAlignment.erased_take
#check @AspisRefine.HonestStoredAlignment.semantic_row
#print axioms AspisRefine.HonestStoredAlignment.semantic_row
#check @AspisRefine.HonestStoredAlignment.aligned
#print axioms AspisRefine.HonestStoredAlignment.aligned
#check @AspisRefine.HonestStoredAlignment.reached
#print axioms AspisRefine.HonestStoredAlignment.reached
#check @AspisRefine.HonestStoredProof.header_length
#print axioms AspisRefine.HonestStoredProof.header_length
#check @AspisRefine.HonestStoredProof.wides_length
#print axioms AspisRefine.HonestStoredProof.wides_length
#check @AspisRefine.HonestStoredProof.wides_canonical
#print axioms AspisRefine.HonestStoredProof.wides_canonical
#check @AspisRefine.HonestStoredProof.front_length
#print axioms AspisRefine.HonestStoredProof.front_length
#check @AspisRefine.HonestStoredProof.front_read
#print axioms AspisRefine.HonestStoredProof.front_read
#check @AspisRefine.HonestStoredProof.length
#print axioms AspisRefine.HonestStoredProof.length
#check @AspisRefine.HonestStoredProof.parsed
#print axioms AspisRefine.HonestStoredProof.parsed
#check @AspisRefine.HonestStoredRun.preCertificate_length
#print axioms AspisRefine.HonestStoredRun.preCertificate_length
#check @AspisRefine.HonestStoredRun.stored_parse
#print axioms AspisRefine.HonestStoredRun.stored_parse
#check @AspisRefine.HonestStoredRun.constructed
#print axioms AspisRefine.HonestStoredRun.constructed
#check @AspisRefine.HonestStoredAlignment.physical
#print axioms AspisRefine.HonestStoredAlignment.physical
