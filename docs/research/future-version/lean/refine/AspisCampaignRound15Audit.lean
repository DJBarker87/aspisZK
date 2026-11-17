import AspisCampaignQueryVerifierPrefix
import AspisX2.Funs
import AspisMerklePreparedQueries

/-! Round 15 joint X20 statement and axiom audit. The sole new coverage
claim ends at query/rho. The later continuation, R9-INPUT-TOTAL and the
joined campaign theorem remain out of scope. -/
set_option pp.fullNames true
set_option pp.universes true

#check @AspisCampaign.SemanticCode.opening_success_state
#print axioms AspisCampaign.SemanticCode.opening_success_state

#check @AspisCampaign.SemanticCode.pairs_keys
#print axioms AspisCampaign.SemanticCode.pairs_keys

#check @AspisCampaign.SemanticCode.model_query_rho_keys
#print axioms AspisCampaign.SemanticCode.model_query_rho_keys

#check @AspisCampaign.SemanticCode.queryRhoAtCode_source
#print axioms AspisCampaign.SemanticCode.queryRhoAtCode_source

#check @AspisCampaign.SemanticCode.queryRhoCode_source
#print axioms AspisCampaign.SemanticCode.queryRhoCode_source

#check @AspisCampaign.SemanticCode.after_opening_query_rho_cut
#print axioms AspisCampaign.SemanticCode.after_opening_query_rho_cut

#check @AspisCampaign.SemanticCode.query_done_replay
#print axioms AspisCampaign.SemanticCode.query_done_replay

#check @AspisCampaign.SemanticCode.replay_of_row_keys
#print axioms AspisCampaign.SemanticCode.replay_of_row_keys

#check @AspisCampaign.SemanticCode.reached_query_rho_replay
#print axioms AspisCampaign.SemanticCode.reached_query_rho_replay

#check @AspisCampaign.SemanticCode.caller_prefix_reached
#print axioms AspisCampaign.SemanticCode.caller_prefix_reached

#check @AspisCampaign.SemanticCode.callerQueryCode_source
#print axioms AspisCampaign.SemanticCode.callerQueryCode_source

#check @AspisCampaign.SemanticCode.caller_query_source_cut
#print axioms AspisCampaign.SemanticCode.caller_query_source_cut

#check @AspisCampaign.SemanticCode.reached_verifier_query_rho_model_replay
#print axioms AspisCampaign.SemanticCode.reached_verifier_query_rho_model_replay

#print AspisCampaign.SemanticCode.callerQueryCode

#print AspisCampaign.SemanticCode.callerQueryPrefix

#print AspisCampaign.SemanticCode.queryRhoCode

#print AspisCampaign.SemanticCode.queryRhoPrefix

#print AspisCampaign.SemanticCode.queryRhoAtCode

#print AspisCampaign.SemanticCode.queryRhoAt

#print AspisCampaign.SemanticCode.attachQuery

#print AspisCampaign.SemanticCode.afterQueryRho

#print AspisCampaign.SemanticCode.afterCallerQuery

#print AspisRefine.Parser.PackedCallerAdmitted

#print AspisRefine.Stage2.InputImage

#print AspisContracts.CoreArraySliceOps.sliceArrayNe

#print AspisContracts.CoreArraySliceOps.arrayMap

#check @AspisRefine.Transcript.queries_model
#print axioms AspisRefine.Transcript.queries_model

#check @AspisRefine.Transcript.queries_byte_behavior
#print axioms AspisRefine.Transcript.queries_byte_behavior

#check @AspisRefine.Transcript.scalar_k_byte_behavior
#print axioms AspisRefine.Transcript.scalar_k_byte_behavior

#check @AspisRefine.Merkle.context_native_merkle
#print axioms AspisRefine.Merkle.context_native_merkle

#check @AspisRefine.Merkle.queriesOf_decode
#print axioms AspisRefine.Merkle.queriesOf_decode
