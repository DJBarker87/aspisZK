import AspisCampaignModelRowLog
import AspisCampaignBoundaryReplay
import AspisStage2TransportOCALib
import AspisCampaignObservedBound
import AspisX2.Funs

/-! Round 12 joint X20 audit. The final campaign statement remains MODEL
ONLY; no joined pinned-verifier theorem is declared in this module. -/
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.SemanticCode.model_run_replay
#print axioms AspisCampaign.SemanticCode.model_run_replay
#check @AspisCampaign.SemanticCode.model_recorded_answer
#print axioms AspisCampaign.SemanticCode.model_recorded_answer
#check @AspisCampaign.SemanticCode.model_public_head
#print axioms AspisCampaign.SemanticCode.model_public_head
#check @AspisCampaign.SemanticCode.public_transcript_model_replay
#print axioms AspisCampaign.SemanticCode.public_transcript_model_replay
#check @AspisCampaign.SemanticCode.bind_prefix_replay
#print axioms AspisCampaign.SemanticCode.bind_prefix_replay
#check @AspisCampaign.SemanticCode.model_rows_replay
#print axioms AspisCampaign.SemanticCode.model_rows_replay
#check @AspisCampaign.SemanticCode.model_transcript_replay
#print axioms AspisCampaign.SemanticCode.model_transcript_replay
#check @AspisCampaign.SemanticCode.model_row_replay
#print axioms AspisCampaign.SemanticCode.model_row_replay
#check @AspisCampaign.SemanticCode.transcript_erasure_off33
#print axioms AspisCampaign.SemanticCode.transcript_erasure_off33
#check @AspisCampaign.SemanticCode.input_image_transcript
#print axioms AspisCampaign.SemanticCode.input_image_transcript
#check @AspisCampaign.SemanticCode.model_causal_state_replay
#print axioms AspisCampaign.SemanticCode.model_causal_state_replay
#check @AspisCampaign.SemanticCode.model_chain_log_covered
#print axioms AspisCampaign.SemanticCode.model_chain_log_covered
#check @AspisCampaign.SemanticCode.model_chain_log_replay
#print axioms AspisCampaign.SemanticCode.model_chain_log_replay
#print AspisContracts.CoreArraySliceOps.sliceArrayNe
#print AspisContracts.CoreArraySliceOps.arrayMap
#print AspisContracts.CoreIteratorAny.chunksExactU8
#print AspisContracts.CoreOptionResultCombinators.unwrapOrElse
#print AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact
#print AspisContracts.TrustedStd.rangeClone
#print AspisCampaign.SourceObservations.VerifierResultFactorisation
#print AspisCampaign.SourceObservations.EntryResultFactorisation
-- Reused MODEL theorem. The requested pinned observed-campaign join is open.
#check @AspisCampaign.Observed.campaign
#print axioms AspisCampaign.Observed.campaign
