import AspisDigRound4
import AspisDigQueriesEval
import AspisDigCircleSemantic

/-! Round-5 coherent overlay: query candidates, whole query value equality,
both total circle samplers and the complete semantic circle wrapper.
The eager query log still needs transport to the lazy query model. -/
#print axioms AspisRefine.QueryCandidates.query_words_total
#print axioms AspisRefine.QueryCandidates.query_words_model
#print axioms AspisRefine.Transcript.queries_eval_model
#print axioms AspisRefine.Transcript.queries_eval_deployed_model
#print axioms AspisRefine.Transcript.queries_model
#print axioms AspisRefine.Transcript.queries_deployed_model
#print axioms AspisRefine.CircleMap.ood_model
#print axioms AspisRefine.CircleMap.circle_sample_model
#print axioms AspisRefine.SemanticTranscript.circle_rows_no_wrap
#print axioms AspisRefine.SemanticTranscript.circle_validated_model
#print axioms AspisRefine.SemanticTranscript.circle_validated_deployed_model
