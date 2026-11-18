import AspisPoolHashTreeDecode3

/-! Lane encoding from an actually validated tree, with plain byte bindings.
The encoder reaches no opaque declaration. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

 def laneBytes3 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) : Array U8 768#usize :=
  Array.make 768#usize
    ([65#u8,83#u8,76#u8,56#u8,2#u8,laneId,8#u8,20#u8] ++ bindingBytes3.val ++
      master.val ++ [bump] ++ List.replicate 7 (0#u8) ++ (treeImage3 tree).val)
    (by simp [-List.reduceReplicate])

 theorem pair_capacity_value3 : aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_CAPACITY =
    .ok (1048576#u64) := by
  obtain ⟨out,he,hv⟩ := spec_result pair_capacity3
  have same : out = 1048576#u64 := by
    apply UScalar.eq_of_val_eq
    simpa using hv
  simpa only [same] using he

 theorem lane_id_guard3 (id : U8) (range : id.val < 8) :
    ¬ core.convert.num.FromUsizeU8.from id ≥ 8#usize := by
  have cast : (core.convert.num.FromUsizeU8.from id).val = id.val := by
    simp only [core.convert.num.FromUsizeU8.from_val_eq]
  simp only [ge_iff_le,UScalar.le_equiv,UScalar.ofNatCore_val_eq,cast]
  omega

 theorem lane_index_guard3 (tree : Tree12) (range : tree.next_leaf_index.val ≤ 2^20) :
    ¬ tree.next_leaf_index > 1048576#u64 := by scalar_tac

 theorem lane_encode3 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (indexRange : tree.next_leaf_index.val ≤ 2^20)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ())) :
    encode_pool_v1_pair_forest_lane_state_v1 ⟨bump,master,laneId,tree⟩ empty =
      .ok (.Ok (laneBytes3 master laneId bump tree)) := by
  have hs : encode_pool_v1_pair_forest_lane_state_v1 ⟨bump,master,laneId,tree⟩ empty
      ⦃ fun out => out = .Ok (laneBytes3 master laneId bump tree) ⦄ := by
    unfold encode_pool_v1_pair_forest_lane_state_v1 POOL_V1_PAIR_FOREST_LANE_COUNT
    simp only [lift,bind_ok,lane_id_guard3 laneId laneRange,ite_false,nonzero_compare3 master nonzero,
      Bool.false_eq_true,pair_capacity_value3,lane_index_guard3 tree indexRange,
      tree_encode3 tree empty valid,core.result.Result.Insts.CoreOpsTry.branch]
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH LANE_MASTER_OFFSET LANE_TREE_OFFSET
    rw [binding_success3,cast8_3,cast20_3]
    simp only [lift,bind_ok]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    all_goals congr 1
    all_goals apply Aeneas.Std.Array.ext
    all_goals simp_all only [Array.set_val_eq]
    all_goals simp [-List.reduceReplicate,laneBytes3,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
      List.take_append,List.drop_append,List.take_take,List.append_assoc,
      POOL_V1_PAIR_FOREST_LANE_MAGIC,POOL_V1_PAIR_FOREST_LANE_VERSION,replicate_set_head3]
    all_goals simp only [List.take_of_length_le (by simp : bindingBytes3.val.length ≤ 32),
      List.take_of_length_le (by simp : master.val.length ≤ 32),
      List.take_of_length_le (by simp : (treeImage3 tree).val.length ≤ 688)]
    all_goals rfl
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms pair_capacity_value3
#print axioms lane_id_guard3
#print axioms lane_index_guard3
#print axioms lane_encode3
end AspisRefine.PoolHash3
end
