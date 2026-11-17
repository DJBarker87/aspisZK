import AspisCampaignReachedVerifierPrefix
import AspisX2.Funs

/-! Round 14: one reached-caller prefix composition, audited in joint X20.
Query/rho and later coverage, R9-INPUT-TOTAL and the joined campaign theorem
are outside this round. -/
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.SemanticCode.reached_beginTail12
#print axioms AspisCampaign.SemanticCode.reached_beginTail12
#check @AspisCampaign.SemanticCode.reached_beginTail3
#print axioms AspisCampaign.SemanticCode.reached_beginTail3
#check @AspisCampaign.SemanticCode.reached_beginTail6
#print axioms AspisCampaign.SemanticCode.reached_beginTail6
#check @AspisCampaign.SemanticCode.reached_beginTail9
#print axioms AspisCampaign.SemanticCode.reached_beginTail9
#check @AspisCampaign.SemanticCode.reached_beginHead
#print axioms AspisCampaign.SemanticCode.reached_beginHead
#check @AspisCampaign.SemanticCode.semanticOpeningCode_source
#print axioms AspisCampaign.SemanticCode.semanticOpeningCode_source
#check @AspisCampaign.SemanticCode.reached_caller_cut
#print axioms AspisCampaign.SemanticCode.reached_caller_cut
#check @AspisCampaign.SemanticCode.reached_caller_model_prefix_replay
#print axioms AspisCampaign.SemanticCode.reached_caller_model_prefix_replay
#check @AspisCampaign.SemanticCode.reached_code_begin12
#print axioms AspisCampaign.SemanticCode.reached_code_begin12
#check @AspisCampaign.SemanticCode.reached_code_begin3
#print axioms AspisCampaign.SemanticCode.reached_code_begin3
#check @AspisCampaign.SemanticCode.reached_code_begin6
#print axioms AspisCampaign.SemanticCode.reached_code_begin6
#check @AspisCampaign.SemanticCode.reached_code_begin9
#print axioms AspisCampaign.SemanticCode.reached_code_begin9
#check @AspisCampaign.SemanticCode.reached_code_beginHead
#print axioms AspisCampaign.SemanticCode.reached_code_beginHead
#check @AspisCampaign.SemanticCode.reached_code_finish
#print axioms AspisCampaign.SemanticCode.reached_code_finish
#check @AspisCampaign.SemanticCode.reached_code_opening_model_replay
#print axioms AspisCampaign.SemanticCode.reached_code_opening_model_replay
#check @AspisCampaign.SemanticCode.code_public_log
#print axioms AspisCampaign.SemanticCode.code_public_log
#check @AspisCampaign.SemanticCode.reached_code_round
#print axioms AspisCampaign.SemanticCode.reached_code_round
#check @AspisCampaign.SemanticCode.reached_code_rounds
#print axioms AspisCampaign.SemanticCode.reached_code_rounds
#check @AspisCampaign.SemanticCode.pure_code_replay
#print axioms AspisCampaign.SemanticCode.pure_code_replay
#check @AspisCampaign.SemanticCode.code_sampler_replay
#print axioms AspisCampaign.SemanticCode.code_sampler_replay
#check @AspisCampaign.SemanticCode.reached_code_samplers
#print axioms AspisCampaign.SemanticCode.reached_code_samplers
#check @AspisCampaign.SemanticCode.reached_code_semantic_model_replay
#print axioms AspisCampaign.SemanticCode.reached_code_semantic_model_replay
#check @AspisCampaign.SemanticCode.reached_finish
#print axioms AspisCampaign.SemanticCode.reached_finish
#check @AspisCampaign.SemanticCode.code_pure_ok
#print axioms AspisCampaign.SemanticCode.code_pure_ok
#check @AspisCampaign.SemanticCode.code_bind_done
#print axioms AspisCampaign.SemanticCode.code_bind_done
#check @AspisCampaign.SemanticCode.reached_eval_bind
#print axioms AspisCampaign.SemanticCode.reached_eval_bind
#check @AspisCampaign.SemanticCode.reached_eval_pure
#print axioms AspisCampaign.SemanticCode.reached_eval_pure
#check @AspisCampaign.SemanticCode.openingCode_source
#print axioms AspisCampaign.SemanticCode.openingCode_source
#check @AspisCampaign.SemanticCode.second_alpha_code_payload
#print axioms AspisCampaign.SemanticCode.second_alpha_code_payload
#check @AspisCampaign.SemanticCode.prepared_opening_cut
#print axioms AspisCampaign.SemanticCode.prepared_opening_cut
#check @AspisCampaign.SemanticCode.reached_opening_model_replay
#print axioms AspisCampaign.SemanticCode.reached_opening_model_replay
#check @AspisCampaign.SemanticCode.reached_round
#print axioms AspisCampaign.SemanticCode.reached_round
#check @AspisCampaign.SemanticCode.reached_round_next
#print axioms AspisCampaign.SemanticCode.reached_round_next
#check @AspisCampaign.SemanticCode.reached_rounds
#print axioms AspisCampaign.SemanticCode.reached_rounds
#check @AspisCampaign.SemanticCode.reached_bind
#print axioms AspisCampaign.SemanticCode.reached_bind
#check @AspisCampaign.SemanticCode.reached_next
#print axioms AspisCampaign.SemanticCode.reached_next
#check @AspisCampaign.SemanticCode.reached_samplers
#print axioms AspisCampaign.SemanticCode.reached_samplers
#check @AspisCampaign.SemanticCode.reached_begin
#print axioms AspisCampaign.SemanticCode.reached_begin
#check @AspisCampaign.SemanticCode.reached_prefix_step
#print axioms AspisCampaign.SemanticCode.reached_prefix_step
#check @AspisCampaign.SemanticCode.reached_fold
#print axioms AspisCampaign.SemanticCode.reached_fold
#check @AspisCampaign.SemanticCode.reached_begin_next
#print axioms AspisCampaign.SemanticCode.reached_begin_next
#check @AspisCampaign.SemanticCode.reached_rounds_next
#print axioms AspisCampaign.SemanticCode.reached_rounds_next
#check @AspisCampaign.SemanticCode.reached_semantic_model_replay
#print axioms AspisCampaign.SemanticCode.reached_semantic_model_replay
#check @AspisCampaign.SemanticCode.buffer_front_cut
#print axioms AspisCampaign.SemanticCode.buffer_front_cut
#check @AspisCampaign.SemanticCode.caller_front_success_cut
#print axioms AspisCampaign.SemanticCode.caller_front_success_cut
#check @AspisCampaign.SemanticCode.callerCode_source
#print axioms AspisCampaign.SemanticCode.callerCode_source
#check @AspisCampaign.SemanticCode.caller_prefix_source_cut
#print axioms AspisCampaign.SemanticCode.caller_prefix_source_cut
#check @AspisCampaign.SemanticCode.reached_verifier_model_prefix_replay
#print axioms AspisCampaign.SemanticCode.reached_verifier_model_prefix_replay
#print AspisContracts.CoreArraySliceOps.sliceArrayNe
#print AspisRefine.Stage2.InputImage
#print AspisRefine.Parser.PackedCallerAdmitted
#print AspisCampaign.SemanticCode.callerPrefix
#print AspisCampaign.SemanticCode.callerCode
