import AspisCheckpointMasterImage94

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix94
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash3 AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_image94
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Digest12) (cbump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1) (ci : Array U8 192#usize)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan))
    (hc : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    ∃ laneSeq : Array U64 8#usize,
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      encode_pool_v1_pair_forest_checkpoint_v1
        (Stored59 root id.pool id.deployment_domain cbump 0#u64 laneSeq) = .ok (.Ok ci) := by
  obtain ⟨laneSeq, hck, hseq, _⟩ := plan_value60 _ _ _ _ _ hp
  refine ⟨laneSeq, hseq, ?_⟩
  rw [hck] at hc
  simpa [Stored59, masterValue3] using hc

#print axioms checkpoint_image94
end AspisRefine.BorrowFix94
end
