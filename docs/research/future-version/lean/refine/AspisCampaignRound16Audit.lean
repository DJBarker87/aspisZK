import AspisCampaignFinalDecisionCut
import AspisX2.Funs
import AspisGeomHsecondOCAProved

/-! Round 16 audit. The new theorem is an exact complete-result source cut.
The post-query model-log replay requested for this round remains unproved.
The retained suffix oracle is visible in decision_cut_at_model_prefix. -/
set_option pp.fullNames true
set_option pp.universes true

#check @AspisCampaign.SemanticCode.admitted_decision_cut
#print axioms AspisCampaign.SemanticCode.admitted_decision_cut
#check @AspisCampaign.SemanticCode.verifier_query_final_decision_cut
#print axioms AspisCampaign.SemanticCode.verifier_query_final_decision_cut
#check @AspisCampaign.SemanticCode.decision_cut_at_model_prefix
#print axioms AspisCampaign.SemanticCode.decision_cut_at_model_prefix

#check @AspisRefine.Parser.verify_hooked_stages
#print axioms AspisRefine.Parser.verify_hooked_stages
#check @AspisRefine.Parser.final_sumcheck_stages
#print axioms AspisRefine.Parser.final_sumcheck_stages

-- Inspect the actual authenticated guard; it is not a premise of the new cut.
#check @AspisRefine.Join.hsecond_oca_proved
#print axioms AspisRefine.Join.hsecond_oca_proved
#print AspisRefine.Join.SecondFoldEndpointOCA
#print AspisRefine.Messages.GeomFact_rhs2
#print AspisRefine.Join.Context
#print AspisCampaign.SemanticCode.afterQueryDecision
#print AspisRefine.Parser.joinFinal
#print AspisRefine.Parser.joinMerkle
