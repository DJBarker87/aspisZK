import AspisCheckpointPlanEncode82
import AspisGlobalRoot57

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix82
open Aeneas Aeneas.Std AspisX2 AspisRefine.PoolHash57 AspisRefine.PoolHash59
open AspisRefine.PoolHash3 AspisRefine.BorrowFix12
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_global_plan82
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (roots : Array Digest12 8#usize) (cbump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : CanonicalNodes12 roots)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ root plan mi ci,
      pair_forest.pool_v1_pair_forest_global_root_v1 roots = .ok root ∧
      plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) ∧
      encode_pool_v1_pair_forest_master_v1 plan.next_master = .ok (.Ok mi) ∧
      encode_pool_v1_pair_forest_checkpoint_v1 plan.checkpoint = .ok (.Ok ci) := by
  obtain ⟨root, hc, hg, _⟩ := global_root57 roots canonical
  obtain ⟨plan, mi, ci, hp, hm, hci⟩ := checkpoint_plan_encode82 id registry authority binding bump lanes root cbump nonzero hc lane_master lane_order lane_bound
  exact ⟨root, plan, mi, ci, hg, hp, hm, hci⟩

#print axioms checkpoint_global_plan82
end AspisRefine.BorrowFix82
end
