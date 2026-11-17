import AspisCampaignTerminalNumeric
import AspisCampaignTerminalShape

/-! Round 6 model audit. No capTerm extremum, terminal decoded-completion
bound, or improved campaign probability inequality is asserted here. -/
#print axioms AspisCampaign.Terminal.circleCeiling_nonneg
#print axioms AspisCampaign.Terminal.circleCeiling_le_pair
#print axioms AspisCampaign.Terminal.terminalEnvelope_nonneg
#check @AspisCampaign.Terminal.TermStart
#check @AspisCampaign.Terminal.absorb_node_iff
#check @AspisCampaign.Terminal.classifier_support
#check @AspisCampaign.Terminal.independent_row_bound
#check @AspisCampaign.Terminal.candidate_capped_le_work
