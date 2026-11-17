import AspisCampaignObservedAudit

/-! Full Round 8 statement audit. -/
set_option pp.fullNames true
#check @AspisCampaign.Observed.run_log
#print axioms AspisCampaign.Observed.run_log
#check @AspisCampaign.Observed.submission_count
#print axioms AspisCampaign.Observed.submission_count
#check @AspisCampaign.Observed.attacker_count
#print axioms AspisCampaign.Observed.attacker_count
#check @AspisCampaign.Observed.issued_budget
#print axioms AspisCampaign.Observed.issued_budget
#check @AspisCampaign.Observed.complete_log_budget
#print axioms AspisCampaign.Observed.complete_log_budget
#check @AspisCampaign.Observed.first_read_budget
#print axioms AspisCampaign.Observed.first_read_budget
#check @AspisCampaign.Observed.collision_mass
#print axioms AspisCampaign.Observed.collision_mass
#check @AspisCampaign.Observed.failureProbability_le_one
#print axioms AspisCampaign.Observed.failureProbability_le_one
#check @AspisCampaign.Observed.submission_position
#print axioms AspisCampaign.Observed.submission_position
#check @AspisCampaign.Observed.item_hit_is_global
#print axioms AspisCampaign.Observed.item_hit_is_global
#check @AspisCampaign.Observed.submission_consistent
#print axioms AspisCampaign.Observed.submission_consistent
#check @AspisCampaign.Observed.snapshot_trace
#print axioms AspisCampaign.Observed.snapshot_trace
#check @AspisCampaign.Observed.snapshot_eval
#print axioms AspisCampaign.Observed.snapshot_eval
#check @AspisCampaign.Observed.snapshot_verdict
#print axioms AspisCampaign.Observed.snapshot_verdict
#check @AspisCampaign.Observed.submission_before_budget
#print axioms AspisCampaign.Observed.submission_before_budget
#check @AspisCampaign.Observed.item_before_budget
#print axioms AspisCampaign.Observed.item_before_budget
#check @AspisCampaign.Observed.item_collision_is_global
#print axioms AspisCampaign.Observed.item_collision_is_global
#check @AspisCampaign.Observed.snapshot_charged_prefix
#print axioms AspisCampaign.Observed.snapshot_charged_prefix
#check @AspisCampaign.Observed.accepted_failure_containment
#print axioms AspisCampaign.Observed.accepted_failure_containment
#check @AspisCampaign.Observed.campaign_mass_pointwise
#print axioms AspisCampaign.Observed.campaign_mass_pointwise
#check @AspisCampaign.Observed.full_weight
#print axioms AspisCampaign.Observed.full_weight
#check @AspisCampaign.Observed.global_decoded_mass
#print axioms AspisCampaign.Observed.global_decoded_mass
#check @AspisCampaign.Observed.failureProbability_terminal
#print axioms AspisCampaign.Observed.failureProbability_terminal
#check @AspisCampaign.Observed.failureProbability_bound
#print axioms AspisCampaign.Observed.failureProbability_bound
#check @AspisCampaign.Observed.failureProbability_100bit
#print axioms AspisCampaign.Observed.failureProbability_100bit
#check @AspisCampaign.Observed.campaign_work
#print axioms AspisCampaign.Observed.campaign_work
#check @AspisCampaign.Observed.campaign
#print axioms AspisCampaign.Observed.campaign
#check @AspisCampaign.Observed.liftVerdict_eval
#print axioms AspisCampaign.Observed.liftVerdict_eval
#check @AspisCampaign.Observed.liftVerdict_counts
#print axioms AspisCampaign.Observed.liftVerdict_counts
#check @AspisCampaign.Observed.liftVerdict_budget
#print axioms AspisCampaign.Observed.liftVerdict_budget
#check @AspisCampaign.Observed.liftVerdict_probability
#print axioms AspisCampaign.Observed.liftVerdict_probability
#check @AspisCampaign.Observed.campaign_verdict_corollary
#print axioms AspisCampaign.Observed.campaign_verdict_corollary
#check @AspisCampaign.Observed.observation_timing
#print axioms AspisCampaign.Observed.observation_timing
#print AspisCampaign.Observed.Strategy
#print AspisCampaign.Observed.submitObserved
#print AspisCampaign.Observed.run
#print AspisCampaign.Observed.counts
#print AspisCampaign.Observed.Budget
#print AspisCampaign.Observed.failureProbability
#print AspisCampaign.failureEvent
