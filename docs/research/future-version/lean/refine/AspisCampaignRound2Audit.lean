import AspisCampaignPositions
import AspisCampaignGlobalMass
import AspisCampaignExtraction

/-! Focused audit of the round-2 partial model results. There is deliberately
no theorem asserting campaign extraction failure containment here. -/
set_option autoImplicit false

#check @AspisCampaign.erase_label
#check @AspisCampaign.run_log
#check @AspisCampaign.submission_count
#check @AspisCampaign.attacker_count
#check @AspisCampaign.issued_budget
#check @AspisCampaign.complete_log_budget
#check @AspisCampaign.first_read_budget
#check @AspisCampaign.collision_mass
#check @AspisCampaign.bfollow_append
#check @AspisCampaign.hitsChain3_append
#check @AspisCampaign.submission_position
#check @AspisCampaign.item_hit_is_global
#check @AspisCampaign.verifier_full_weight
#check @AspisCampaign.full_weight
#check @AspisCampaign.fullCharge_nonneg
#check @AspisCampaign.global_decoded_mass
#check @AspisCampaign.campaignFailureMass_nonneg
#check @AspisCampaign.campaignFailureMass_le_one
#check @AspisCampaign.failureProbability_le_one
#check @AspisCampaign.failureProbability_le_work_of_large

#print axioms AspisCampaign.erase_label
#print axioms AspisCampaign.run_log
#print axioms AspisCampaign.submission_count
#print axioms AspisCampaign.attacker_count
#print axioms AspisCampaign.issued_budget
#print axioms AspisCampaign.complete_log_budget
#print axioms AspisCampaign.first_read_budget
#print axioms AspisCampaign.collision_mass
#print axioms AspisCampaign.bfollow_append
#print axioms AspisCampaign.hitsChain3_append
#print axioms AspisCampaign.submission_position
#print axioms AspisCampaign.item_hit_is_global
#print axioms AspisCampaign.verifier_full_weight
#print axioms AspisCampaign.full_weight
#print axioms AspisCampaign.fullCharge_nonneg
#print axioms AspisCampaign.global_decoded_mass
#print axioms AspisCampaign.campaignFailureMass_nonneg
#print axioms AspisCampaign.campaignFailureMass_le_one
#print axioms AspisCampaign.failureProbability_le_one
#print axioms AspisCampaign.failureProbability_le_work_of_large
