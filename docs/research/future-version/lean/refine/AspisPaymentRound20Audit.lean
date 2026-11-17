import AspisPaymentObservationGap20
import AspisPaymentPhysicalBound19

/-! Round 20 keeps the existing inequality unchanged: no refinement row is
removed on the strength of an observation countermodel. The full signature
below is the before AND after statement. Custody/trace and experiment-image
realization are still required. -/
set_option pp.deepTerms true
set_option pp.maxSteps 1000000
set_option pp.fullNames true
set_option pp.piBinderNames true
#check @AspisRefine.Payment.physical_payout_without_extraction_bound19
#print axioms AspisRefine.Payment.physical_payout_without_extraction_bound19
#check @AspisRefine.Payment.physical_observation_failed_call20
#print axioms AspisRefine.Payment.physical_observation_failed_call20
#check @AspisRefine.Payment.physical_observation_relabel20
#print axioms AspisRefine.Payment.physical_observation_relabel20
