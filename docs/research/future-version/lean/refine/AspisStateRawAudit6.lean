import AspisStateRawBounds6

/-! Full signatures and primitive contract expansion for the round-6 ledger.
Axiom inventories are printed once in the defining source modules. -/
set_option pp.fullNames true
set_option pp.piBinderNames true
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
#check @AspisRefine.State.RawBounds6.all_source_bounds6
#check @AspisRefine.State.RawBounds6.f3_same_frame6
#check @AspisRefine.State.RawCheckpoint6.checkpoint_length6
#check @AspisRefine.State.RawCheckpoint6.checkpoint_master_frame6
#check @AspisRefine.State.RawCheckpoint6.checkpoint_computed_bounds6
#check @AspisRefine.State.RawDeposit6.prepared_copy_length6
#check @AspisRefine.State.RawDeposit6.prepared_frame6
#check @AspisRefine.State.RawDeposit6.deposit_plan_prefix6
#check @AspisRefine.State.RawDeposit6.deposit_plan_unique6
#check @AspisRefine.State.RawDeposit6.selected_page_prefix6
#check @AspisRefine.State.RawDeposit6.deposit_settlement_frame6
#check @AspisRefine.State.RawDeposit6.deposit_stage_lengths6
#check @AspisRefine.State.RawDeposit6.deposit_computed_bounds6
#check @AspisRefine.State.RawRetained6.pda_frame6
#check @AspisRefine.State.RawRetained6.pda_copy_frame6
#check @AspisRefine.State.RawInitialize6.lane_retained6
#check @AspisRefine.State.RawInitialize6.initialize_computed_bounds6
#check @AspisRefine.State.RawInitialize6.initialize_retained_copies6
#check @AspisRefine.State.RawRetained6.owner_copy_endpoint6
#check @AspisRefine.State.RawRetained6.raw_invoke6
#check @AspisRefine.State.RawRetained6.raw_invoke_signed6
#check @AspisRefine.State.RawRetained6.raw_invoke_copy_v16
#check @AspisRefine.State.RawRetained6.raw_invoke_copy_two_v16
#check @AspisRefine.State.RawRetained6.raw_invoke_signed_copy_v16
#check @AspisRefine.State.RawRetained6.raw_invoke_signed_copy_owner_and_account_v16
#check @AspisRefine.State.RawRetained6.continued6
#check @AspisRefine.State.RawRetained6.owner_copy_frame6
#check @AspisRefine.State.RawRetained6.vault_frame6
#print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyState6
#print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.ownerCopyFrame6
#print AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.unsignedCopyFrame6
#print AspisContracts.SdkInstructionBuilders.unseededWritable6
#print AspisRefine.State.Fold9.AllWriteBounds9
