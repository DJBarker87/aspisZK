import AspisCheckpointWithdrawJoint60
import AspisCheckpointPlanEncode82

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix95
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix60 AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_master_image95
    (mv : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (G : AspisRefine.BorrowFix12.Digest12) (bump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 mv lanes G bump = .ok (.Ok plan))
    (mint tokenBytes registry authority binding : Array U8 32#usize)
    (hmint : mv.identity.asset_mint = mint) (htok : mv.identity.token_program = tokenBytes)
    (hasset : mv.identity.asset_id = 1#u32)
    (hpol : mv.verifier_policy = ⟨0#u8,registry,authority,binding⟩)
    (hmask : mv.initialized_lane_mask = 255#u8)
    (mi wi : Array U8 384#usize)
    (plannedEncode : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi)) :
    ∃ laneSeq nx, U64.checked_add mv.next_checkpoint_sequence 1#u64 = some nx ∧
      (∀ i : Fin 8, laneSeq.val[i.val]'(by simp) = (lanes.val[i.val]'(by simp)).tree.next_leaf_index) ∧
      (encode_pool_v1_pair_forest_master_v1
        (MasterValue60 mv.identity.pool mint tokenBytes mv.identity.deployment_domain registry authority binding 1#u32 mv.bump nx laneSeq) = .ok (.Ok wi) → wi = mi) := by
  obtain ⟨laneSeq, _, hseq, _, _, _, nx, hadd, hmaster⟩ := plan_value60 mv lanes G bump plan hp
  refine ⟨laneSeq, nx, hadd, hseq, ?_⟩
  intro witnessEncode
  rw [hmaster, master_eq60 mv mint tokenBytes registry authority binding hmint htok hasset hpol hmask nx laneSeq] at plannedEncode
  have h := plannedEncode.symm.trans witnessEncode
  have h := Result.ok_injective h
  injection h with h
  exact h.symm

#print axioms checkpoint_master_image95
end AspisRefine.BorrowFix95
end
