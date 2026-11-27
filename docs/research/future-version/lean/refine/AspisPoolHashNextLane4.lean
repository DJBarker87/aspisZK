import AspisPoolHashFrontierIter4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool

theorem next_lane_step4 (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty)
    (i : Usize) (hi : i.val < 20) :
    pair_forest.next_pair_forest_lane_v1_loop.body lane.bump lane.master lane.lane_id
      result.verified_afterstate.next_pair_index result.verified_afterstate.next_root result.verified_afterstate.next_frontier
      (frontierIter result.verified_afterstate.next_frontier i) =
      .ok (.cont (frontierIter result.verified_afterstate.next_frontier (Usize.wrapping_add i 1#usize))) := by
  have emptyRead := empty_read_level3 empty i (by omega)
  unfold pair_forest.next_pair_forest_lane_v1_loop.body
  rw [frontier_next4 _ i hi,bind_ok]
  try dsimp only
  by_cases zero : (U64.wrapping_shr result.verified_afterstate.next_pair_index (UScalar.cast .U32 i) &&& (1#u64)) = 0#u64
  · have same := shaped_comparison4 _ _ empty shape i hi zero
    have node : frontierAt result.verified_afterstate.next_frontier ⟨i.val,hi⟩ = emptyAt3 empty i.val := by
      unfold frontierAt emptyAt3
      simpa only [dif_pos (by omega : i.val < 21)] using same
    simp [Aeneas.Std.uncurry,lift,bind_tc_eq,zero,ite_true,emptyOk,bind_ok,emptyRead,node,field_array_ne_self3,Bool.false_eq_true,ite_false]
  · simp [Aeneas.Std.uncurry,lift,bind_tc_eq,zero]

theorem next_lane_suffix4 (lane : Lane12) (result : TerminalResult18) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 result.verified_afterstate.next_pair_index result.verified_afterstate.next_frontier empty)
    (i : Usize) (hi : i.val ≤ 20) :
    pair_forest.next_pair_forest_lane_v1_loop (frontierIter result.verified_afterstate.next_frontier i)
      lane.bump lane.master lane.lane_id result.verified_afterstate.next_pair_index
      result.verified_afterstate.next_root result.verified_afterstate.next_frontier =
      .ok (.Ok ⟨lane.bump,lane.master,lane.lane_id,
        ⟨result.verified_afterstate.next_pair_index,result.verified_afterstate.next_root,result.verified_afterstate.next_frontier⟩⟩) := by
  by_cases small : i.val < 20
  · unfold pair_forest.next_pair_forest_lane_v1_loop
    rw [loop.eq_1]
    try dsimp only
    rw [next_lane_step4 lane result empty emptyOk shape i small,bind_ok]
    try dsimp only
    apply next_lane_suffix4 lane result empty emptyOk shape _ (by have := (frontier_indices i small).2.2.2; omega)
  · unfold pair_forest.next_pair_forest_lane_v1_loop
    rw [loop.eq_1]
    try dsimp only
    unfold pair_forest.next_pair_forest_lane_v1_loop.body
    rw [frontier_done4 _ i (by omega)]
    simp [bind_tc_eq]
termination_by 20-i.val
decreasing_by
  have := (frontier_indices i small).2.2.2
  omega

theorem next_lane4 : NextLaneRowGoal18 := by
  intro row lane result empty emptyOk bound increment shape
  have add : U64.checked_add lane.tree.next_leaf_index 1#u64 = some result.verified_afterstate.next_pair_index := by
    have addition : (lane.tree.next_leaf_index + 1#u64 : Result U64)
        ⦃ fun x => x = result.verified_afterstate.next_pair_index ⦄ := by
      step*
      all_goals scalar_tac
    obtain ⟨_,he,rfl⟩ := spec_result addition
    unfold U64.checked_add core.num.checked_add_UScalar
    rw [he]
    rfl
  have eqRow := row (some result.verified_afterstate.next_pair_index) (some result.verified_afterstate.next_pair_index)
  have scan := next_lane_suffix4 lane result empty emptyOk shape 0#usize (by scalar_tac)
  refine ⟨⟨lane.bump,lane.master,lane.lane_id,
    ⟨result.verified_afterstate.next_pair_index,result.verified_afterstate.next_root,result.verified_afterstate.next_frontier⟩⟩,
    ?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  unfold pair_forest.next_pair_forest_lane_v1
  simp [add,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    eqRow,decide_true,bind_ok,Bool.not_true,Bool.false_eq_true,ite_false,lift,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,
    bind_tc_eq]
  simpa only [frontierIter,UScalar.ofNatCore_val_eq] using scan

#print axioms next_lane_step4
#print axioms next_lane_suffix4
#print axioms next_lane4
end AspisRefine.PoolHash4
end
