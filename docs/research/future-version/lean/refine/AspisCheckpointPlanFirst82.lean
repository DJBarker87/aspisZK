import AspisCheckpointLaneSequence80

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix82
open Aeneas Aeneas.Std AspisX2 AspisRefine.PoolHash59 AspisRefine.BorrowFix80
open aspis_statement.pool_v1.pair_forest_accounts

def laneSequences82 (lanes : Array LaneState59 8#usize) : Array U64 8#usize :=
  Array.make 8#usize [
    (lanes.val[0]'(by simp)).tree.next_leaf_index,
    (lanes.val[1]'(by simp)).tree.next_leaf_index,
    (lanes.val[2]'(by simp)).tree.next_leaf_index,
    (lanes.val[3]'(by simp)).tree.next_leaf_index,
    (lanes.val[4]'(by simp)).tree.next_leaf_index,
    (lanes.val[5]'(by simp)).tree.next_leaf_index,
    (lanes.val[6]'(by simp)).tree.next_leaf_index,
    (lanes.val[7]'(by simp)).tree.next_leaf_index]

theorem checkpoint_plan_first82
    (master : PoolV1PairForestMasterV1) (lanes : Array LaneState59 8#usize)
    (root : Array aspis_core.field.M31 8#usize) (bump : U8)
    (valid : validate_master master = .ok (.Ok ()))
    (mask : master.initialized_lane_mask = POOL_V1_PAIR_FOREST_ALL_LANES_MASK)
    (canonical : digest_is_canonical root = .ok true)
    (first : master.has_checkpoint = false)
    (sequence : master.next_checkpoint_sequence = 0#u64)
    (next_valid : validate_master { master with has_checkpoint := true, next_checkpoint_sequence := 1#u64, last_checkpoint_lane_sequences := laneSequences82 lanes } = .ok (.Ok ()))
    (lane_master : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).master = master.identity.pool)
    (lane_order : ∀ i : Fin 8, core.convert.num.FromUsizeU8.from (lanes.val[i.val]'(by simp)).lane_id =
      UScalar.ofNat i.val (by scalar_tac))
    (lane_bound : ∀ i : Fin 8, (lanes.val[i.val]'(by simp)).tree.next_leaf_index ≤ 1048576#u64) :
    ∃ plan, plan_pool_v1_pair_forest_checkpoint_v1 master lanes root bump = .ok (.Ok plan) := by
  have r0 := read59 lanes 0 (by omega)
  have l0 := checkpoint_lane_sequence80 (lanes.val[0]'(by simp)) 0#usize master.identity.pool
    (lane_master ⟨0, by omega⟩) (lane_order ⟨0, by omega⟩) (lane_bound ⟨0, by omega⟩)
  have r1 := read59 lanes 1 (by omega)
  have l1 := checkpoint_lane_sequence80 (lanes.val[1]'(by simp)) 1#usize master.identity.pool
    (lane_master ⟨1, by omega⟩) (lane_order ⟨1, by omega⟩) (lane_bound ⟨1, by omega⟩)
  have r2 := read59 lanes 2 (by omega)
  have l2 := checkpoint_lane_sequence80 (lanes.val[2]'(by simp)) 2#usize master.identity.pool
    (lane_master ⟨2, by omega⟩) (lane_order ⟨2, by omega⟩) (lane_bound ⟨2, by omega⟩)
  have r3 := read59 lanes 3 (by omega)
  have l3 := checkpoint_lane_sequence80 (lanes.val[3]'(by simp)) 3#usize master.identity.pool
    (lane_master ⟨3, by omega⟩) (lane_order ⟨3, by omega⟩) (lane_bound ⟨3, by omega⟩)
  have r4 := read59 lanes 4 (by omega)
  have l4 := checkpoint_lane_sequence80 (lanes.val[4]'(by simp)) 4#usize master.identity.pool
    (lane_master ⟨4, by omega⟩) (lane_order ⟨4, by omega⟩) (lane_bound ⟨4, by omega⟩)
  have r5 := read59 lanes 5 (by omega)
  have l5 := checkpoint_lane_sequence80 (lanes.val[5]'(by simp)) 5#usize master.identity.pool
    (lane_master ⟨5, by omega⟩) (lane_order ⟨5, by omega⟩) (lane_bound ⟨5, by omega⟩)
  have r6 := read59 lanes 6 (by omega)
  have l6 := checkpoint_lane_sequence80 (lanes.val[6]'(by simp)) 6#usize master.identity.pool
    (lane_master ⟨6, by omega⟩) (lane_order ⟨6, by omega⟩) (lane_bound ⟨6, by omega⟩)
  have r7 := read59 lanes 7 (by omega)
  have l7 := checkpoint_lane_sequence80 (lanes.val[7]'(by simp)) 7#usize master.identity.pool
    (lane_master ⟨7, by omega⟩) (lane_order ⟨7, by omega⟩) (lane_bound ⟨7, by omega⟩)
  unfold plan_pool_v1_pair_forest_checkpoint_v1
  simp only [valid, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, mask, bne_self_eq_false,
    Bool.false_eq_true, ite_false, canonical, ite_true,
    r0, l0, r1, l1, r2, l2, r3, l3, r4, l4, r5, l5, r6, l6, r7, l7, first, sequence]
  have add : core.num.checked_add_UScalar (0#u64) (1#u64) = some (1#u64) := by decide
  simp only [lift, U64.checked_add, add, bind_ok]
  simp only [mask, laneSequences82] at next_valid
  simp only [next_valid, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
  exact ⟨_, rfl⟩

#print axioms checkpoint_plan_first82
end AspisRefine.BorrowFix82
end
