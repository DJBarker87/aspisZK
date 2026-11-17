import AspisCampaignSourceObservations
import AspisStage2TransportOCALib
import AspisX2.Funs
import AspisCampaignObservedBound

/-! Round 9 full statements. Joint X20 imports; no observation replay premise
is supplied to any campaign/security theorem. -/
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.SourceObservations.error_log_exact
#print axioms AspisCampaign.SourceObservations.error_log_exact
#check @AspisCampaign.SourceObservations.error_exact
#print axioms AspisCampaign.SourceObservations.error_exact
#check @AspisCampaign.SourceObservations.finish_rejected
#print axioms AspisCampaign.SourceObservations.finish_rejected
#check @AspisCampaign.SourceObservations.instruction_not_admitted
#print axioms AspisCampaign.SourceObservations.instruction_not_admitted
#check @AspisCampaign.SourceObservations.instruction_adapter_rejected
#print axioms AspisCampaign.SourceObservations.instruction_adapter_rejected
#check @AspisRefine.Stage2.entry_emitted
#print axioms AspisRefine.Stage2.entry_emitted
#check @AspisRefine.Stage2.observed_runtime_iff
#print axioms AspisRefine.Stage2.observed_runtime_iff
#check @AspisRefine.Stage2.rust_failure_bound_oca_lib
#print axioms AspisRefine.Stage2.rust_failure_bound_oca_lib
#check @AspisRefine.Adapter.stage2_owned_success
#print axioms AspisRefine.Adapter.stage2_owned_success
#check @AspisRefine.Adapter.returned_statement_result
#print axioms AspisRefine.Adapter.returned_statement_result
#check @AspisCampaign.Observed.submitObserved
#check @AspisCampaign.SourceObservations.VerifierResultFactorisation
#print AspisCampaign.SourceObservations.VerifierResultFactorisation
#check @AspisCampaign.SourceObservations.EntryResultFactorisation
#print AspisCampaign.SourceObservations.EntryResultFactorisation

#check @AspisCampaign.Observed.campaign
#print axioms AspisCampaign.Observed.campaign
