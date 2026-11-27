import AspisPoolHashAuthenticatedWrite4

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix22
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool

@[step] theorem authenticated_write_spec4 (a : Frontier12) (bytes : Slice U8)
    (length : bytes.val.length = 688) :
    pair_forest.encode_lane_from_authenticated_result_v1_loop2
      ⟨⟨Array.to_slice a,0⟩,0#usize⟩ bytes ⦃ fun out => out.val.length = 688 ⦄ := by
  obtain ⟨out,he,hl⟩ := authenticated_write_suffix4 a bytes length 0#usize (by scalar_tac)
  change pair_forest.encode_lane_from_authenticated_result_v1_loop2
    (frontierIter a 0#usize) bytes ⦃ fun out => out.val.length = 688 ⦄
  rw [he]
  simpa only [spec_ok] using hl

theorem authenticated_lane4 : AuthenticatedLanePositiveGoal22 := by
  intro lane empty emptyOk nonzero laneRange positive bound rootCanonical nodes shape
  have scan := authenticated_shape4 lane.tree.next_leaf_index lane.tree.frontier empty emptyOk shape
  have nonzeroIndex : lane.tree.next_leaf_index ≠ 0#u64 := by scalar_tac
  have hs : pair_forest.encode_lane_from_authenticated_result_v1 lane
      ⦃ fun out => ∃ bytes, out = .Ok bytes ⦄ := by
    unfold pair_forest.encode_lane_from_authenticated_result_v1
    simp only [aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      lane_id_guard3 _ laneRange,ite_false,nonzero_compare3 _ nonzero,
      Bool.false_eq_true,bind_ok,pair_capacity_value3,lane_index_guard3 _ bound,
      scan,ite_true,nonzeroIndex,lift,digest_encoder_returns,
      core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    unfold aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES
      aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    rw [binding_success3]
    simp only [bind_ok,lift]
    step*
    all_goals simp_all only [Slice.length,Array.length_eq,Array.length_to_slice,
      Slice.setSlice!_val,Slice.set_val_eq,List.length_setSlice!,List.length_set]
    all_goals scalar_tac
  obtain ⟨_,he,bytes,rfl⟩ := spec_result hs
  exact ⟨bytes,he⟩

#print axioms authenticated_write_spec4
#print axioms authenticated_lane4
end AspisRefine.PoolHash4
