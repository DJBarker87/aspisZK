import AspisRR41SharpFreshKS
import AspisRR33CoverageKernel
import AspisRRCostedPreimage

/-! Round 43 prerequisite audit. No numerical RR_honest endpoint is asserted. -/
set_option autoImplicit false
#check @AspisRR.Round41.sharper_freshKS
#print axioms AspisRR.Round41.sharper_freshKS
#check @AspisRR.RootSplit.root_split_score
#print axioms AspisRR.RootSplit.root_split_score
#check @AspisRR.RootSplit.RR_honest_round7_split
#print axioms AspisRR.RootSplit.RR_honest_round7_split
#check @AspisRR.Operational.honest_public_campaign_transport
#print axioms AspisRR.Operational.honest_public_campaign_transport
#check @AspisRR.Round33.coverage_campaign
#print axioms AspisRR.Round33.coverage_campaign
#check @AspisRR.RootCoverage.aspis_reused_root_opening_bound
#print axioms AspisRR.RootCoverage.aspis_reused_root_opening_bound
#check @AspisRR.CostedPreimage.extracted_preimage
#print axioms AspisRR.CostedPreimage.extracted_preimage
