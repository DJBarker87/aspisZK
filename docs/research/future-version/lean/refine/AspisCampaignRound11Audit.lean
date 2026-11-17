import AspisCampaignPrepareCode
import AspisCampaignBoundaryReplay
import AspisStage2TransportOCALib
import AspisCampaignObservedBound
import AspisX2.Funs

/-! Round 11 statements and axioms audit. The observed campaign theorem at
its end is MODEL ONLY. No pinned observed-campaign join is claimed here. -/
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.SemanticCode.beginTail12_source
#print axioms AspisCampaign.SemanticCode.beginTail12_source
#check @AspisCampaign.SemanticCode.beginTail3_source
#print axioms AspisCampaign.SemanticCode.beginTail3_source
#check @AspisCampaign.SemanticCode.beginTail6_source
#print axioms AspisCampaign.SemanticCode.beginTail6_source
#check @AspisCampaign.SemanticCode.beginTail9_source
#print axioms AspisCampaign.SemanticCode.beginTail9_source
#check @AspisCampaign.SemanticCode.circleValidated_source
#print axioms AspisCampaign.SemanticCode.circleValidated_source
#check @AspisCampaign.SemanticCode.recorded_answers
#print axioms AspisCampaign.SemanticCode.recorded_answers
#check @AspisCampaign.SemanticCode.program_replay
#print axioms AspisCampaign.SemanticCode.program_replay
#check @AspisCampaign.SemanticCode.code_replay
#print axioms AspisCampaign.SemanticCode.code_replay
#check @AspisCampaign.SemanticCode.semantic_source_replay
#print axioms AspisCampaign.SemanticCode.semantic_source_replay
#check @AspisCampaign.SemanticCode.prepared_source_replay
#print axioms AspisCampaign.SemanticCode.prepared_source_replay
#check @AspisCampaign.SemanticCode.afterPrefixCode_source
#print axioms AspisCampaign.SemanticCode.afterPrefixCode_source
#check @AspisCampaign.SemanticCode.prepareAfterPrefixCode_source
#print axioms AspisCampaign.SemanticCode.prepareAfterPrefixCode_source
#check @AspisCampaign.SemanticCode.prepare_packed_model_code
#print axioms AspisCampaign.SemanticCode.prepare_packed_model_code
#check @AspisCampaign.SemanticCode.prepare_after_prefix_source_replay
#print axioms AspisCampaign.SemanticCode.prepare_after_prefix_source_replay
#check @AspisCampaign.SemanticCode.preparedNew_source
#print axioms AspisCampaign.SemanticCode.preparedNew_source
#check @AspisCampaign.SemanticCode.secondAlpha_source
#print axioms AspisCampaign.SemanticCode.secondAlpha_source
#check @AspisCampaign.SemanticCode.begin_head_exact
#print axioms AspisCampaign.SemanticCode.begin_head_exact
#check @AspisCampaign.SemanticCode.beginSemantic_source
#print axioms AspisCampaign.SemanticCode.beginSemantic_source
#check @AspisCampaign.SemanticCode.semanticFinish_source
#print axioms AspisCampaign.SemanticCode.semanticFinish_source
#check @AspisCampaign.SemanticCode.semanticInit_source
#print axioms AspisCampaign.SemanticCode.semanticInit_source
#check @AspisCampaign.SemanticCode.publicTranscript_source
#print axioms AspisCampaign.SemanticCode.publicTranscript_source
#check @AspisCampaign.SemanticCode.semanticRound_source
#print axioms AspisCampaign.SemanticCode.semanticRound_source
#check @AspisCampaign.SemanticCode.semanticRounds_source
#print axioms AspisCampaign.SemanticCode.semanticRounds_source
#check @AspisCampaign.SemanticCode.run_ite
#print axioms AspisCampaign.SemanticCode.run_ite
#check @AspisCampaign.SemanticCode.run_controlFlow
#print axioms AspisCampaign.SemanticCode.run_controlFlow
#check @AspisCampaign.SemanticCode.run_pair
#print axioms AspisCampaign.SemanticCode.run_pair
#check @AspisCampaign.SemanticCode.semanticValidated_source
#print axioms AspisCampaign.SemanticCode.semanticValidated_source
#check @AspisCampaign.SemanticCode.semanticVerify_source
#print axioms AspisCampaign.SemanticCode.semanticVerify_source
#print AspisCampaign.SourceObservations.VerifierResultFactorisation
#print AspisCampaign.SourceObservations.EntryResultFactorisation
#print AspisRefine.Stage2.InputImage
#print AspisContracts.CoreArraySliceOps.sliceArrayNe
#print AspisContracts.CoreArraySliceOps.arrayMap
#print AspisContracts.CoreIteratorAny.chunksExactU8
#print AspisContracts.CoreOptionResultCombinators.unwrapOrElse
#print AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact
#print AspisContracts.TrustedStd.rangeClone

-- REUSED MODEL statement; NOT a joined pinned-verifier theorem.
#check @AspisCampaign.Observed.campaign
#print axioms AspisCampaign.Observed.campaign
