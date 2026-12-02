import AspisStage2TransportOCALib
import AspisRRKSC5Final

-- Print style B (notation off, universes shown), to compare statement text with FINAL-COMPARISON-PASS5.json.
-- Landing audit of 1 December 2026: the six statements of FINAL-COMPARISON-PASS5.json (aspis/relayer-switch-20261201)
-- and the five campaign statements, fully qualified, no open directive.
set_option pp.fullNames true
set_option pp.maxSteps 2000000
set_option pp.notation false
set_option pp.universes true
#check @AspisRefine.Stage2.rust_failure_bound_oca_seven_ctx
#print axioms AspisRefine.Stage2.rust_failure_bound_oca_seven_ctx
#check @AspisRefine.Stage2.rust_failure_bound_oca_seven
#print axioms AspisRefine.Stage2.rust_failure_bound_oca_seven
#check @AspisRefine.Stage2.deployed_acceptance_oca_seven
#print axioms AspisRefine.Stage2.deployed_acceptance_oca_seven
#check @AspisRefine.Stage2.rust_failure_bound_oca_lib_ctx
#print axioms AspisRefine.Stage2.rust_failure_bound_oca_lib_ctx
#check @AspisRefine.Stage2.rust_failure_bound_oca_lib
#print axioms AspisRefine.Stage2.rust_failure_bound_oca_lib
#check @AspisRefine.Stage2.deployed_acceptance_oca_lib
#print axioms AspisRefine.Stage2.deployed_acceptance_oca_lib
#check @AspisRR.RoundKSC5.campaign_D4_final
#print axioms AspisRR.RoundKSC5.campaign_D4_final
