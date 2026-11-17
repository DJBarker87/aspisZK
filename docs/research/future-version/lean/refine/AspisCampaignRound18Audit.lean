import AspisCampaignAcceptedReplay

/-! Statement audit only. Round 18 establishes the accepted branch, and does
not instantiate the rejected observation branch or the joined theorem. -/
set_option pp.fullNames true
set_option pp.universes true
#check @AspisCampaign.SemanticCode.accepted_collision_global
#print axioms AspisCampaign.SemanticCode.accepted_collision_global
#check @AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision
#print axioms AspisCampaign.SemanticCode.accepted_verifier_replay_off_global_collision
#check @AspisCampaign.SemanticCode.accepted_post_query_replay_off_global_collision
#print axioms AspisCampaign.SemanticCode.accepted_post_query_replay_off_global_collision
#print AspisContracts.CoreArraySliceOps.sliceArrayNe
#print AspisContracts.CoreArraySliceOps.arrayMap
#print AspisContracts.CoreIteratorAny.chunksExactU8
#print AspisContracts.CoreOptionResultCombinators.unwrapOrElse
#print AspisRefine.Stage2.InputImage
#print AspisRefine.Join.Context
#print AspisRefine.Collision.LeafDupColl
#print AspisR1.BinCombinedMerkleCollision.Coll
#check @AspisCampaign.Observed.collision_mass
#print axioms AspisCampaign.Observed.collision_mass
