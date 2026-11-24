import AspisCheckpointMasterImage95

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix95
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix60 AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_image95
    (mv : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : AspisRefine.BorrowFix12.Digest12) (bump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan))
    (first : mv.next_checkpoint_sequence = 0#u64)
    (ci wi : Array U8 192#usize)
    (plannedEncode : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    ∃ laneSeq, (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      (encode_pool_v1_pair_forest_checkpoint_v1
        (CheckpointValue60 0#u64 laneSeq G mv.identity.pool mv.identity.deployment_domain bump) = .ok (.Ok wi) → wi = ci) := by
  obtain ⟨laneSeq, hc, hseq, _, _, _, _, _, _⟩ := plan_value60 mv lanes G bump plan hp
  refine ⟨laneSeq, hseq, ?_⟩
  intro witnessEncode
  rw [hc, first] at plannedEncode
  change encode_pool_v1_pair_forest_checkpoint_v1
    (CheckpointValue60 0#u64 laneSeq G mv.identity.pool mv.identity.deployment_domain bump) = .ok (.Ok ci) at plannedEncode
  have h := plannedEncode.symm.trans witnessEncode
  have h := Result.ok_injective h
  injection h with h
  exact h.symm

#print axioms checkpoint_image95
end AspisRefine.BorrowFix95
end
