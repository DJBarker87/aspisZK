import AspisStateRawFinal12

/-! Statement and premise inventory only; no unchanged gate replay. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print AspisRefine.State.RawNullifier12.Published12
#print AspisRefine.State.RawNullifier12.PublishedRoot12
#print AspisRefine.State.RawDesign1.Domain1
#print AspisRefine.State.RawDesign1.Target1
#print AspisRefine.State.RawDesign1.MarkerSafety1
#print AspisRefine.State.RawDesign1.Solvency1
#print AspisRefine.State.RawSequence11.RootRows11
#print AspisRefine.State.RawSequence11.PoolRows11
#print AspisRefine.Pool.VaultCons.Hybrid16.TransactionEvidence16
#print AspisRefine.Payment.ConcreteVerifierAccepts
#print AspisCampaign.Nullifier.Extracted
#print AspisCampaign.Nullifier.NoteCommitmentCollision
#print AspisCampaign.Nullifier.OwnerKeyCollision
#check @AspisRefine.State.RawNullifier12.digest_eq12
#print axioms AspisRefine.State.RawNullifier12.digest_eq12
