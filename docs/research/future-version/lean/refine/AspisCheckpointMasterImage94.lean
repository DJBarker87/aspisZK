import AspisCheckpointWithdrawJoint60
import AspisCheckpointRunObservations91

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix94
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix60 AspisRefine.PoolHash3
open AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_master_image94
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Digest12) (cbump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1) (mi : Array U8 384#usize)
    (asset : id.asset_id = 1#u32)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan))
    (hm : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi)) :
    ∃ laneSeq : Array U64 8#usize,
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      encode_pool_v1_pair_forest_master_v1
        (MasterValue60 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding 1#u32 bump 1#u64 laneSeq) = .ok (.Ok mi) := by
  obtain ⟨laneSeq, _, hseq, _, _, _, nx, hnx, hnext⟩ := plan_value60 _ _ _ _ _ hp
  have hn : nx = 1#u64 := by
    have add : U64.checked_add (0#u64) (1#u64) = some (1#u64) := by decide
    simp only [masterValue3] at hnx
    rw [add] at hnx
    exact Option.some.inj hnx |>.symm
  subst nx
  have he := master_eq60 (masterValue3 id registry authority binding bump)
    id.asset_mint id.token_program registry authority binding rfl rfl (by simpa [masterValue3] using asset) rfl rfl 1#u64 laneSeq
  refine ⟨laneSeq, hseq, ?_⟩
  rw [hnext, he] at hm
  exact hm

#print axioms checkpoint_master_image94
end AspisRefine.BorrowFix94
end
