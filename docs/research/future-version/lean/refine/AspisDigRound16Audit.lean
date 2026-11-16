import AspisDigHmerkle
import AspisDigHweights

/-! Combined final Round-16 statement and axioms audit. -/
set_option pp.proofs false

#print AspisRefine.Join.DigFact_preparedAlignment
#print AspisRefine.GeomFact_equalityTables

#check @AspisRefine.Messages.readRows_challenge
#print axioms AspisRefine.Messages.readRows_challenge

#check @AspisRefine.SemanticTranscript.circle_row_value
#print axioms AspisRefine.SemanticTranscript.circle_row_value

#check @AspisRefine.Messages.hmerkle
#print axioms AspisRefine.Messages.hmerkle

#check @AspisRefine.Messages.hweights
#print axioms AspisRefine.Messages.hweights

#check @AspisRefine.Messages.matching_read_scalars
#print axioms AspisRefine.Messages.matching_read_scalars

#check @AspisRefine.Messages.scalar_ordinary_success_value
#print axioms AspisRefine.Messages.scalar_ordinary_success_value

#check @AspisRefine.Messages.prepared_end_scalars
#print axioms AspisRefine.Messages.prepared_end_scalars

#check @AspisRefine.Messages.semantic_read_challenge
#print axioms AspisRefine.Messages.semantic_read_challenge

#check @AspisRefine.Messages.opening_view_values
#print axioms AspisRefine.Messages.opening_view_values

#check @AspisRefine.Messages.recordChallenge_causal
#print axioms AspisRefine.Messages.recordChallenge_causal

#check @AspisRefine.Messages.packed_semantic_values
#print axioms AspisRefine.Messages.packed_semantic_values

#check @AspisRefine.Messages.DigFact_preparedAlignment
#print axioms AspisRefine.Messages.DigFact_preparedAlignment

#check @AspisRefine.Messages.prepared_new_scalar_fields
#print axioms AspisRefine.Messages.prepared_new_scalar_fields

#check @AspisRefine.Messages.prepared_samples_causal_values
#print axioms AspisRefine.Messages.prepared_samples_causal_values

#check @AspisRefine.SemanticTranscript.recordBlock_fold
#print axioms AspisRefine.SemanticTranscript.recordBlock_fold

#check @AspisRefine.SemanticTranscript.begin_round_prefix
#print axioms AspisRefine.SemanticTranscript.begin_round_prefix

#check @AspisRefine.SemanticTranscript.begin_rounds
#print axioms AspisRefine.SemanticTranscript.begin_rounds

#check @AspisRefine.SemanticTranscript.begin_rounds_first
#print axioms AspisRefine.SemanticTranscript.begin_rounds_first

#check @AspisRefine.SemanticTranscript.verify_finish_values
#print axioms AspisRefine.SemanticTranscript.verify_finish_values

#check @AspisRefine.SemanticTranscript.semantic_round_values
#print axioms AspisRefine.SemanticTranscript.semantic_round_values

#check @AspisRefine.SemanticTranscript.semantic_rounds_values
#print axioms AspisRefine.SemanticTranscript.semantic_rounds_values

#check @AspisRefine.SemanticTranscript.semantic_success_value
#print axioms AspisRefine.SemanticTranscript.semantic_success_value

#check @AspisRefine.SemanticTranscript.verified_values
#print axioms AspisRefine.SemanticTranscript.verified_values
