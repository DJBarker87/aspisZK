import AspisCampaignRound7Audit

/-! Full Round 7 statements and axioms; a model audit, not source refinement. -/
#check @AspisCampaign.Terminal.terminal_init_none
#print axioms AspisCampaign.Terminal.terminal_init_none
#check @AspisCampaign.Terminal.terminal_payload
#print axioms AspisCampaign.Terminal.terminal_payload
#check @AspisCampaign.Terminal.indexed_payload
#print axioms AspisCampaign.Terminal.indexed_payload
#check @AspisCampaign.Terminal.semantic_message
#print axioms AspisCampaign.Terminal.semantic_message
#check @AspisCampaign.Terminal.opening_message
#print axioms AspisCampaign.Terminal.opening_message
#check @AspisCampaign.Terminal.joint_message
#print axioms AspisCampaign.Terminal.joint_message
#check @AspisCampaign.Terminal.restored_message
#print axioms AspisCampaign.Terminal.restored_message
#check @AspisCampaign.Terminal.restored_row_bound
#print axioms AspisCampaign.Terminal.restored_row_bound
#check @AspisCampaign.Terminal.component_bound_terminal
#print axioms AspisCampaign.Terminal.component_bound_terminal
#check @AspisCampaign.Terminal.decoded_bound_terminal
#print axioms AspisCampaign.Terminal.decoded_bound_terminal
#check @AspisCampaign.Terminal.raw_decoded_bound_terminal
#print axioms AspisCampaign.Terminal.raw_decoded_bound_terminal
#check @AspisCampaign.Terminal.row_le_terminalClass
#print axioms AspisCampaign.Terminal.row_le_terminalClass
#check @AspisCampaign.Terminal.terminalClass_le
#print axioms AspisCampaign.Terminal.terminalClass_le
#check @AspisCampaign.Terminal.literal_terminal_le
#print axioms AspisCampaign.Terminal.literal_terminal_le
#check @AspisCampaign.Terminal.adaptive_terminal_le
#print axioms AspisCampaign.Terminal.adaptive_terminal_le
#check @AspisCampaign.Terminal.final_terminal_zero
#print axioms AspisCampaign.Terminal.final_terminal_zero
#check @AspisCampaign.Terminal.decFinal_terminal_le
#print axioms AspisCampaign.Terminal.decFinal_terminal_le
#check @AspisCampaign.Terminal.campaignCharge_le
#print axioms AspisCampaign.Terminal.campaignCharge_le
#check @AspisCampaign.Terminal.campaignCharge_nonneg
#print axioms AspisCampaign.Terminal.campaignCharge_nonneg
#check @AspisCampaign.Terminal.campaignCharge_terminal
#print axioms AspisCampaign.Terminal.campaignCharge_terminal
#check @AspisCampaign.Terminal.decFinal_le_campaignCharge
#print axioms AspisCampaign.Terminal.decFinal_le_campaignCharge
#check @AspisCampaign.Terminal.node_terminal
#print axioms AspisCampaign.Terminal.node_terminal
#check @AspisCampaign.Terminal.leaf_terminal
#print axioms AspisCampaign.Terminal.leaf_terminal
#check @AspisCampaign.Terminal.terminalReads_ite
#print axioms AspisCampaign.Terminal.terminalReads_ite
#check @AspisCampaign.Terminal.terminalReads_bind
#print axioms AspisCampaign.Terminal.terminalReads_bind
#check @AspisCampaign.Terminal.terminalReads_eval
#print axioms AspisCampaign.Terminal.terminalReads_eval
#check @AspisCampaign.Terminal.leaves_terminal
#print axioms AspisCampaign.Terminal.leaves_terminal
#check @AspisCampaign.Terminal.level_terminal
#print axioms AspisCampaign.Terminal.level_terminal
#check @AspisCampaign.Terminal.levels_terminal
#print axioms AspisCampaign.Terminal.levels_terminal
#check @AspisCampaign.Terminal.tail_terminal
#print axioms AspisCampaign.Terminal.tail_terminal
#check @AspisCampaign.Terminal.merged_terminal
#print axioms AspisCampaign.Terminal.merged_terminal
#check @AspisCampaign.Terminal.short_terminal
#print axioms AspisCampaign.Terminal.short_terminal
#check @AspisCampaign.Terminal.mergedAll_terminal
#print axioms AspisCampaign.Terminal.mergedAll_terminal
#check @AspisCampaign.Terminal.decision_terminal
#print axioms AspisCampaign.Terminal.decision_terminal
#check @AspisCampaign.Round7.weight_mono
#print axioms AspisCampaign.Round7.weight_mono
#check @AspisCampaign.Round7.terminal_weight
#print axioms AspisCampaign.Round7.terminal_weight
#check @AspisCampaign.Round7.verifier_full_weight
#print axioms AspisCampaign.Round7.verifier_full_weight
#check @AspisCampaign.Round7.full_weight
#print axioms AspisCampaign.Round7.full_weight
#check @AspisCampaign.Round7.fullCharge_nonneg
#print axioms AspisCampaign.Round7.fullCharge_nonneg
#check @AspisCampaign.Round7.global_decoded_mass
#print axioms AspisCampaign.Round7.global_decoded_mass
#check @AspisCampaign.Round7.failureProbability_terminal
#print axioms AspisCampaign.Round7.failureProbability_terminal
#check @AspisCampaign.Round7.failureProbability_bound
#print axioms AspisCampaign.Round7.failureProbability_bound
#check @AspisCampaign.Round7.failureProbability_100bit
#print axioms AspisCampaign.Round7.failureProbability_100bit
#check @AspisCampaign.Round7.campaign_work
#print axioms AspisCampaign.Round7.campaign_work
#check @AspisCampaign.Terminal.rowAtomCap_nonneg
#print axioms AspisCampaign.Terminal.rowAtomCap_nonneg
#check @AspisCampaign.Terminal.pmean_mono
#print axioms AspisCampaign.Terminal.pmean_mono
#check @AspisCampaign.Terminal.blaw_mono
#print axioms AspisCampaign.Terminal.blaw_mono
#check @AspisCampaign.Terminal.literal_terminal_row_le
#print axioms AspisCampaign.Terminal.literal_terminal_row_le
#check @AspisCampaign.Terminal.adaptive_terminal_row_le
#print axioms AspisCampaign.Terminal.adaptive_terminal_row_le
#check @AspisCampaign.Terminal.decFinal_terminal_row_le
#print axioms AspisCampaign.Terminal.decFinal_terminal_row_le
#check @AspisCampaign.Round7.singleton_weight_le
#print axioms AspisCampaign.Round7.singleton_weight_le
#check @AspisCampaign.Round7.initialization_cap
#print axioms AspisCampaign.Round7.initialization_cap
#check @AspisCampaign.Round7.row_zero_absorb_cap
#print axioms AspisCampaign.Round7.row_zero_absorb_cap
#check @AspisCampaign.Round7.squeeze_cap
#print axioms AspisCampaign.Round7.squeeze_cap
#check @AspisCampaign.Round7.advance_cap
#print axioms AspisCampaign.Round7.advance_cap
#check @AspisCampaign.Round7.query_scan_cap
#print axioms AspisCampaign.Round7.query_scan_cap
#check @AspisCampaign.Round7.reseed_cap
#print axioms AspisCampaign.Round7.reseed_cap
#check @AspisCampaign.Round7.row_caps
#print axioms AspisCampaign.Round7.row_caps
#check @AspisCampaign.Round7.terminal_first_read_row_mass
#print axioms AspisCampaign.Round7.terminal_first_read_row_mass
#check @AspisCampaign.Round7.rhs_explicit
#print axioms AspisCampaign.Round7.rhs_explicit
#check @AspisCampaign.Round7.campaign
#print axioms AspisCampaign.Round7.campaign
#check @AspisCampaign.Round7.rhs_range
#print axioms AspisCampaign.Round7.rhs_range
