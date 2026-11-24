import AspisCheckpointImage94
import AspisCheckpointCommonSequences116

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix121
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix60 AspisRefine.BorrowFix82
open AspisRefine.BorrowFix94 AspisRefine.BorrowFix116
open AspisRefine.PoolHash3 AspisRefine.PoolHash59 AspisRefine.PoolHash60
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_images121
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Digest12) (cbump : U8)
    (plan : PoolV1PairForestCheckpointPlanV1)
    (mi : Array U8 384#usize) (ci : Array U8 192#usize)
    (asset : id.asset_id = 1#u32)
    (hp : plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan))
    (hm : encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi))
    (hc : encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci)) :
    encode_pool_v1_pair_forest_master_v1
      (MasterValue60 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding 1#u32 bump 1#u64 (laneSequences82 lanes)) = .ok (.Ok mi) ∧
    encode_pool_v1_pair_forest_checkpoint_v1
      (Stored59 root id.pool id.deployment_domain cbump 0#u64 (laneSequences82 lanes)) = .ok (.Ok ci) := by
  obtain ⟨ms, hms, hme⟩ := checkpoint_master_image94 id registry authority binding bump lanes root cbump plan mi asset hp hm
  obtain ⟨cs, hcs, hce⟩ := checkpoint_image94 id registry authority binding bump lanes root cbump plan ci hp hc
  obtain ⟨me, ce, _⟩ := checkpoint_common_sequences116 lanes ms cs hms hcs
  simpa only [me, ce] using And.intro hme hce

#print axioms checkpoint_images121
end AspisRefine.BorrowFix121
end
