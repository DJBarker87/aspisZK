import AspisPoolHashLaneEncode3

/-! Lane header projections and inverse, under exactly the adopted byte
comparison predicate and the explicitly validated source-tree precondition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle
attribute [local irreducible] treeImage3

 theorem lane_parts3 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (laneBytes3 master laneId bump tree)) {«end» := 4#usize} =
      .ok (Array.to_slice POOL_V1_PAIR_FOREST_LANE_MAGIC) ∧
    Slice.index_usize (Array.to_slice (laneBytes3 master laneId bump tree)) (4#usize) = .ok (2#u8) ∧
    Slice.index_usize (Array.to_slice (laneBytes3 master laneId bump tree)) (5#usize) = .ok laneId ∧
    Slice.index_usize (Array.to_slice (laneBytes3 master laneId bump tree)) (6#usize) = .ok (8#u8) ∧
    Slice.index_usize (Array.to_slice (laneBytes3 master laneId bump tree)) (7#usize) = .ok (20#u8) ∧
    rangeSlice2 (Array.to_slice (laneBytes3 master laneId bump tree)) (8#usize) (40#usize) =
      .ok (Array.to_slice bindingBytes3) ∧
    rangeSlice2 (Array.to_slice (laneBytes3 master laneId bump tree)) (40#usize) (72#usize) =
      .ok (Array.to_slice master) ∧
    rangeSlice2 (Array.to_slice (laneBytes3 master laneId bump tree)) (73#usize) (80#usize) =
      .ok (Array.to_slice (zeroBytes3 (7#usize))) ∧
    Slice.index_usize (Array.to_slice (laneBytes3 master laneId bump tree)) (72#usize) = .ok bump ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      (Array.to_slice (laneBytes3 master laneId bump tree)) {start := 80#usize} =
      .ok (Array.to_slice (treeImage3 tree)) := by
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,laneBytes3,List.slice,Array.to_slice,
    Array.repeat,Slice.eq_iff,List.take_append,List.drop_append,POOL_V1_PAIR_FOREST_LANE_MAGIC,
    Slice.index_usize]

 theorem lane_decode3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (indexRange : tree.next_leaf_index.val ≤ 2^20) (rootCanonical : CanonicalWords11 tree.root)
    (frontierCanonical : CanonicalNodes12 tree.frontier)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ())) :
    decode_pool_v1_pair_forest_lane_state_v1 (Array.to_slice (laneBytes3 master laneId bump tree)) empty =
      .ok (.Ok ⟨bump,master,laneId,tree⟩) := by
  obtain ⟨magic,version,lane,count,depth,format,masterRead,reserved,bumpRead,treeRead⟩ :=
    lane_parts3 master laneId bump tree
  have decode := tree_decode3 row tree empty rootCanonical frontierCanonical valid
  unfold decode_pool_v1_pair_forest_lane_state_v1
  simp only [array_len12,lane_size12,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_PAIR_FOREST_LANE_VERSION,bne_self_eq_false]
  unfold POOL_V1_PAIR_FOREST_LANE_COUNT aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  simp only [lane,lift,bind_ok,lane_id_guard3 laneId laneRange,ite_false,
    count,cast8_3,depth,cast20_3,bne_self_eq_false,Bool.false_eq_true]
  simp only [format,binding_success3,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false]
  unfold LANE_MASTER_OFFSET LANE_TREE_OFFSET
  simp only [masterRead,AspisRefine.BorrowFix10.copy_array_slice10,core.result.Result.unwrap,
    nonzero_compare3 master nonzero,bind_ok,Bool.false_eq_true,ite_false,
    reserved,zero_byte_scan3,treeRead,decode,core.result.Result.Insts.CoreOpsTry.branch,
    pair_capacity_value3,lane_index_guard3 tree indexRange,bumpRead]

#print axioms lane_parts3
#print axioms lane_decode3
end AspisRefine.PoolHash3
end
