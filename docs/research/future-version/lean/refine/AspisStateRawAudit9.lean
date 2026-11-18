import AspisStateRawAuthenticated9

/-! Final integration audit for the new F6 declarations only. Accepted imported
gates are reused by reference and are not replayed. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#print AspisRefine.State.RawAdmission9.Address9
#print AspisRefine.State.RawDesign1.Withdrawal1
#print AspisRefine.State.RawDesign1.Recorded1
#print AspisContracts.SdkTypeModels.poolPubkeyBytes
#check @AspisRefine.State.RawAdmission9.same_address9
#print axioms AspisRefine.State.RawAdmission9.same_address9
#check @AspisRefine.State.RawAdmission9.planned_address9
#print axioms AspisRefine.State.RawAdmission9.planned_address9
#check @AspisRefine.State.RawAdmission9.prepare_address9
#print axioms AspisRefine.State.RawAdmission9.prepare_address9
#check @AspisRefine.State.RawAdmission9.terminal_selection9
#print axioms AspisRefine.State.RawAdmission9.terminal_selection9
#check @AspisRefine.State.RawAdmission9.raw_selection9
#print axioms AspisRefine.State.RawAdmission9.raw_selection9
#check @AspisRefine.State.RawAdmission9.loaded_withdrawal9
#print axioms AspisRefine.State.RawAdmission9.loaded_withdrawal9
#check @AspisRefine.State.RawAdmission9.withdrawal_selection9
#print axioms AspisRefine.State.RawAdmission9.withdrawal_selection9
#check @AspisRefine.State.RawAdmission9.equal_withdrawals9
#print axioms AspisRefine.State.RawAdmission9.equal_withdrawals9
#check @AspisRefine.State.RawAdmission9.f6_same_frame9
#print axioms AspisRefine.State.RawAdmission9.f6_same_frame9

#check @AspisRefine.State.RawAdmission9.authenticated_scope9
#print axioms AspisRefine.State.RawAdmission9.authenticated_scope9
#check @AspisRefine.State.RawAdmission9.public_scope_master9
#print axioms AspisRefine.State.RawAdmission9.public_scope_master9
#check @AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9
#print axioms AspisRefine.State.RawAdmission9.equal_authenticated_withdrawals9
