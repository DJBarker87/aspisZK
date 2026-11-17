import AspisPaymentPhysicalBound19

set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true

#check @AspisRefine.Payment.return_last_of_setter_suffix
#print axioms AspisRefine.Payment.return_last_of_setter_suffix
#check @AspisRefine.Payment.runtime_join_of_setter_suffix
#print axioms AspisRefine.Payment.runtime_join_of_setter_suffix
#check @AspisRefine.Payment.handler_context19
#print axioms AspisRefine.Payment.handler_context19
#check @AspisRefine.Payment.run_context19_spec
#print axioms AspisRefine.Payment.run_context19_spec
#check @AspisRefine.Payment.run_context19_accepts
#print axioms AspisRefine.Payment.run_context19_accepts
#check @AspisRefine.Payment.payment_extractor_statement19
#print axioms AspisRefine.Payment.payment_extractor_statement19
#check @AspisRefine.Payment.payout_without_extraction_bound19
#print axioms AspisRefine.Payment.payout_without_extraction_bound19
#check @AspisRefine.Payment.physical_payout_without_extraction_bound19
#print axioms AspisRefine.Payment.physical_payout_without_extraction_bound19
#print AspisRefine.Payment.physicalPayout19
#print AspisRefine.Payment.payWithoutExtraction19
#print AspisRefine.Payment.RunContext19
#print AspisRefine.Payment.Targets.EntryReconstruction
#print AspisRefine.Payment.Targets.EntryBorrowDomain
#print AspisRefine.Payment.Targets.SetterSuffix
#print AspisRefine.Payment.Targets.ReturnLast

#print AspisRefine.Payment.Targets.CanonicalVault19
#print AspisRefine.Payment.Targets.PoolHistoryCreation19
#print AspisRefine.Payment.Targets.PoolHistoryAuthority19
#print AspisRefine.Payment.Targets.PoolHistoryPrestate19
#print AspisRefine.Payment.Targets.PoolUpgradeAuthority19
#print AspisRefine.Payment.Targets.PoolImageAt19
