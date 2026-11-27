import AspisPoolHashShape4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool
attribute [local irreducible] frontierImage frontierAt digestEncoderBytes

theorem invariant_frontier_step4 (tree : Tree12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (state : Frontier12) (i : Usize) (hi : i.val < 20)
    (canonical : CanonicalWords11 (frontierAt tree.frontier ⟨i.val,hi⟩)) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body
      (Array.to_slice (treeImage3 tree)) tree.next_leaf_index state 0#u8 i =
      .ok (.cont (Aeneas.Std.Array.set state i (frontierAt tree.frontier ⟨i.val,hi⟩),
        0#u8,Usize.wrapping_add i (1#usize))) := by
  have hlt : i < aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH := by
    unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
    scalar_tac
  have update : Array.update state i (frontierAt tree.frontier ⟨i.val,hi⟩) =
      .ok (Aeneas.Std.Array.set state i (frontierAt tree.frontier ⟨i.val,hi⟩)) := by
    simp [Array.update,hi]
    rfl
  have emptyRead := empty_read_level3 empty i (by omega)
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body
  simp only [ite_true,hlt,lift,bind_ok,treeImage3,
    frontier_block_read tree.frontier (treeHeader3 tree) i hi,
    shared_array_slice2,core.result.Result.unwrap,decode_encoded2 _ canonical,update]
  by_cases zero : (U64.wrapping_shr tree.next_leaf_index (UScalar.cast .U32 i) &&& (1#u64)) = 0#u64
  · have same := shaped_comparison4 tree.next_leaf_index tree.frontier empty shape i hi zero
    have node : frontierAt tree.frontier ⟨i.val,hi⟩ = emptyAt3 empty i.val := by
      unfold frontierAt emptyAt3
      simpa only [dif_pos (by omega : i.val < 21)] using same
    simp only [zero,ite_true,emptyOk,bind_ok,emptyRead,node,
      field_array_ne_self3]
    simp [bind_tc_eq]
  · simp [zero,bind_tc_eq]

#print axioms invariant_frontier_step4
end AspisRefine.PoolHash4
end
