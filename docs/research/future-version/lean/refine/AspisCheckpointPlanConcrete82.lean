import AspisCheckpointPlanFirst82
import AspisCheckpointMasterValid61

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix82
open Aeneas Aeneas.Std AspisX2 AspisRefine.PoolHash59 AspisRefine.PoolHash3
open AspisRefine.BorrowFix60 AspisRefine.BorrowFix61
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_plan_concrete82
    (id : aspis_statement.pool_v1.format.PoolIdentityV1)
    (registry authority binding : Array U8 32#usize) (bump : U8)
    (lanes : Array LaneState59 8#usize) (root : Array aspis_core.field.M31 8#usize) (cbump : U8)
    (nonzero : ∀ bytes ∈ [id.pool,id.asset_mint,id.token_program,id.deployment_domain,registry,authority,binding],
      bytes.val ≠ List.replicate 32 (0#u8))
    (canonical : digest_is_canonical root = .ok true)
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = id.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ plan, plan_pool_v1_pair_forest_checkpoint_v1 (masterValue3 id registry authority binding bump) lanes root cbump = .ok (.Ok plan) := by
  have bound : ∀ n ∈ (laneSequences82 lanes).val, n.val ≤ 1048576 := by
    intro n hn
    change n ∈ [(lanes.val[0]'(by simp)).tree.next_leaf_index, (lanes.val[1]'(by simp)).tree.next_leaf_index, (lanes.val[2]'(by simp)).tree.next_leaf_index, (lanes.val[3]'(by simp)).tree.next_leaf_index, (lanes.val[4]'(by simp)).tree.next_leaf_index, (lanes.val[5]'(by simp)).tree.next_leaf_index, (lanes.val[6]'(by simp)).tree.next_leaf_index, (lanes.val[7]'(by simp)).tree.next_leaf_index] at hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
    · subst n; have h := lane_bound ⟨0, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨1, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨2, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨3, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨4, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨5, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨6, by omega⟩; scalar_tac
    · subst n; have h := lane_bound ⟨7, by omega⟩; scalar_tac
  have next := checkpoint_master_valid61 id.pool id.asset_mint id.token_program id.deployment_domain registry authority binding id.asset_id bump 1#u64 (laneSequences82 lanes) nonzero (by decide) bound
  apply checkpoint_plan_first82 (masterValue3 id registry authority binding bump) lanes root cbump
  · exact master_valid3 id registry authority binding bump nonzero
  · simp [masterValue3, POOL_V1_PAIR_FOREST_ALL_LANES_MASK]
  · exact canonical
  · rfl
  · rfl
  · simpa [masterValue3, MasterValue60, policy3] using next
  · exact lane_master
  · exact lane_order
  · exact lane_bound

#print axioms checkpoint_plan_concrete82
end AspisRefine.BorrowFix82
end
