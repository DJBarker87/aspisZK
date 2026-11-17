import AspisCampaignBoundaryReplay
import AspisStage2TransportOCALib
import AspisX2.Funs
import AspisCampaignObservedBound

/-! Round 10 final joint X20 statement audit. The model campaign theorem
below has not been joined to arbitrary emitted observations. -/
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.InputBoundary.verifier_front_gate
#print axioms AspisCampaign.InputBoundary.verifier_front_gate
#check @AspisCampaign.InputBoundary.verifier_wrong_length
#print axioms AspisCampaign.InputBoundary.verifier_wrong_length
#check @AspisCampaign.InputBoundary.header_rejection_replay
#print axioms AspisCampaign.InputBoundary.header_rejection_replay
#check @AspisCampaign.InputBoundary.finish_result_exact
#print axioms AspisCampaign.InputBoundary.finish_result_exact
#check @AspisCampaign.InputBoundary.finish_header_rejection
#print axioms AspisCampaign.InputBoundary.finish_header_rejection
#check @AspisCampaign.InputBoundary.inputImage_exists_iff
#print axioms AspisCampaign.InputBoundary.inputImage_exists_iff
#check @AspisCampaign.InputBoundary.continueVerifier_non_success
#print axioms AspisCampaign.InputBoundary.continueVerifier_non_success
#check @AspisCampaign.InputBoundary.verifier_domain_split
#print axioms AspisCampaign.InputBoundary.verifier_domain_split
#check @AspisCampaign.InputBoundary.scan_rejection_replay
#print axioms AspisCampaign.InputBoundary.scan_rejection_replay
#check @AspisCampaign.InputBoundary.outside_inputImage_iff
#print axioms AspisCampaign.InputBoundary.outside_inputImage_iff
#check @AspisCampaign.InputBoundary.verifier_outside_admission
#print axioms AspisCampaign.InputBoundary.verifier_outside_admission
#check @AspisCampaign.InputBoundary.boundary_result_replay
#print axioms AspisCampaign.InputBoundary.boundary_result_replay
#print AspisCampaign.SourceObservations.VerifierResultFactorisation
#print AspisCampaign.SourceObservations.EntryResultFactorisation
#check @AspisContracts.CoreArraySliceOps.sliceArrayNe
#print AspisContracts.CoreArraySliceOps.sliceArrayNe
#check @AspisContracts.CoreArraySliceOps.arrayMap
#print AspisContracts.CoreArraySliceOps.arrayMap
#check @AspisContracts.CoreIteratorAny.chunksExactU8
#print AspisContracts.CoreIteratorAny.chunksExactU8
#check @AspisContracts.CoreOptionResultCombinators.unwrapOrElse
#print AspisContracts.CoreOptionResultCombinators.unwrapOrElse
#check @AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact
#print AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact
#check @AspisContracts.TrustedStd.rangeClone
#print AspisContracts.TrustedStd.rangeClone
#check @AspisRefine.Stage2.rust_failure_bound_oca_lib
#print axioms AspisRefine.Stage2.rust_failure_bound_oca_lib
#check @AspisCampaign.Observed.campaign
#print axioms AspisCampaign.Observed.campaign
