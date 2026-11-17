import AspisRR33AcceptedPrefix
import AspisRR33WorkLedger
import AspisRR33CoverageKernel
import AspisRR33FallbackRegion

/-! Focused round-33 closure audit. No RR_honest theorem is asserted. -/
set_option autoImplicit false
#check @AspisRR.Round33.accepted_prefix_attached
#check @AspisRR.Round33.total_work
#check @AspisRR.Round33.conditional_coverage88
#check @AspisRR.Round33.coverage_campaign
#check @AspisRR.Round33.fallback_region_iff
#check @AspisRR.Round33.fallback_normalised_iff
#check @AspisRR.Round33.fallback_fails_through_27
#check @AspisRR.Round33.baseline_minimum
#print axioms AspisRR.Round33.accepted_prefix_attached
#print axioms AspisRR.Round33.total_work
#print axioms AspisRR.Round33.coverage_campaign
#print axioms AspisRR.Round33.fallback_region_iff
#print axioms AspisRR.Round33.fallback_fails_through_27
