import AspisCollisionConsistency
import AspisCollisionFailureBound
import AspisCollisionLeaves
import AspisCollisionModelLog
import AspisCollisionTransport

/-! Focused combined type and axioms audit; no release-manifest replay. -/

#check @AspisRefine.Collision.merged_duplicate_digest
#print axioms AspisRefine.Collision.merged_duplicate_digest

#check @AspisRefine.Collision.merged_duplicate_preimage
#print axioms AspisRefine.Collision.merged_duplicate_preimage

#check @AspisRefine.Collision.merged_duplicate_payload
#print axioms AspisRefine.Collision.merged_duplicate_payload

#check @AspisRefine.Collision.packed_at_occurrence
#print axioms AspisRefine.Collision.packed_at_occurrence

#check @AspisRefine.Collision.union_at
#print axioms AspisRefine.Collision.union_at

#check @AspisRefine.Collision.failure_union_collision_bound40P_model
#print axioms AspisRefine.Collision.failure_union_collision_bound40P_model

#check @AspisRefine.Collision.failure_union_collision_le_per_query_model
#print axioms AspisRefine.Collision.failure_union_collision_le_per_query_model

#check @AspisRefine.Collision.verifyMerged_reads_occurrence
#print axioms AspisRefine.Collision.verifyMerged_reads_occurrence

#check @AspisRefine.Collision.leafDupColl_subset
#print axioms AspisRefine.Collision.leafDupColl_subset

#check @AspisRefine.Collision.merged_reads_in_exp
#print axioms AspisRefine.Collision.merged_reads_in_exp

#check @AspisRefine.Collision.leafDupColl_in_exp
#print axioms AspisRefine.Collision.leafDupColl_in_exp

#check @AspisRefine.Collision.transport_offCollision
#print axioms AspisRefine.Collision.transport_offCollision

#check @AspisRefine.Collision.failure_bound_offCollision
#print axioms AspisRefine.Collision.failure_bound_offCollision

#check @AspisRefine.Collision.failure_per_query_offCollision
#print axioms AspisRefine.Collision.failure_per_query_offCollision
