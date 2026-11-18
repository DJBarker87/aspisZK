import AspisStateRawSpendScope13
import AspisStateRawSpendCases13

/-! Statement and premise inventory only; no unchanged gate replay. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print AspisRefine.State.RawSpend13.Published13
#print AspisRefine.State.RawSpend13.PublishedRoot13
#print AspisRefine.State.RawDesign1.Domain1
#print AspisRefine.State.RawSpend13.Target13
#print AspisRefine.State.RawSpend13.MarkerSafety13
#print AspisRefine.State.RawDesign1.Solvency1
#print AspisRefine.State.RawSequence11.RootRows11
#print AspisRefine.State.RawSequence11.PoolRows11
#print AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16
#print AspisRefine.Payment.ConcreteVerifierAccepts
#print AspisCampaign.Nullifier.Extracted
#print AspisCampaign.Nullifier.NoteCommitmentCollision
#print AspisCampaign.Nullifier.OwnerKeyCollision

#check @AspisRefine.State.RawSpend13.withdrawal_is_spend13
#print axioms AspisRefine.State.RawSpend13.withdrawal_is_spend13

#check @AspisRefine.State.RawSpend13.transfer_is_spend13
#print axioms AspisRefine.State.RawSpend13.transfer_is_spend13

#check @AspisRefine.State.RawSpend13.f8_from_domain13
#print axioms AspisRefine.State.RawSpend13.f8_from_domain13

#check @AspisRefine.State.RawSpend13.attempts_induction13
#print axioms AspisRefine.State.RawSpend13.attempts_induction13

#check @AspisRefine.State.RawSpend13.primitives13
#print axioms AspisRefine.State.RawSpend13.primitives13

#check @AspisRefine.State.RawSpend13.publication13
#print axioms AspisRefine.State.RawSpend13.publication13

#check @AspisRefine.State.RawSpend13.state_solvency13
#print axioms AspisRefine.State.RawSpend13.state_solvency13

#check @AspisRefine.State.RawSpend13.extracted_same_nullifier13
#print axioms AspisRefine.State.RawSpend13.extracted_same_nullifier13

#check @AspisRefine.State.RawSpend13.equal_marker13
#print axioms AspisRefine.State.RawSpend13.equal_marker13

#check @AspisRefine.State.RawSpend13.no_double_spend_solvency13
#print axioms AspisRefine.State.RawSpend13.no_double_spend_solvency13

#check @AspisRefine.State.RawSpend13.empty_interval13
#print axioms AspisRefine.State.RawSpend13.empty_interval13

#check @AspisRefine.State.RawSpend13.compose_interval13
#print axioms AspisRefine.State.RawSpend13.compose_interval13

#check @AspisRefine.State.RawSpend13.root_interval13
#print axioms AspisRefine.State.RawSpend13.root_interval13

#check @AspisRefine.State.RawSpend13.roots_induction13
#print axioms AspisRefine.State.RawSpend13.roots_induction13

#check @AspisRefine.State.RawSpend13.committed_induction13
#print axioms AspisRefine.State.RawSpend13.committed_induction13

#check @AspisRefine.State.RawSpend13.f8_marker_safety13
#print axioms AspisRefine.State.RawSpend13.f8_marker_safety13

#check @AspisRefine.State.RawSpend13.failed_interval13
#print axioms AspisRefine.State.RawSpend13.failed_interval13

#check @AspisRefine.State.RawSpend13.published_projection13
#print axioms AspisRefine.State.RawSpend13.published_projection13

#check @AspisRefine.State.RawSpend13.terminal_published13
#print axioms AspisRefine.State.RawSpend13.terminal_published13

#check @AspisRefine.State.RawSpend13.raw_published13
#print axioms AspisRefine.State.RawSpend13.raw_published13

#check @AspisRefine.State.RawSpend13.result_transfer13
#print axioms AspisRefine.State.RawSpend13.result_transfer13

#check @AspisRefine.State.RawSpend13.checked_spend_nullifier13
#print axioms AspisRefine.State.RawSpend13.checked_spend_nullifier13

#check @AspisRefine.State.RawSpend13.f6_spend13
#print axioms AspisRefine.State.RawSpend13.f6_spend13

#check @AspisRefine.State.RawSpend13.spend_selection13
#print axioms AspisRefine.State.RawSpend13.spend_selection13

#check @AspisRefine.State.RawSpend13.equal_spends13
#print axioms AspisRefine.State.RawSpend13.equal_spends13

#check @AspisRefine.State.RawSpend13.root_step13
#print axioms AspisRefine.State.RawSpend13.root_step13
