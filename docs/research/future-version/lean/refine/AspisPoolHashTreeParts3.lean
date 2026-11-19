import AspisPoolHashTreeEncode3

/-! Header projections are transported through the frontier frame theorem.
No frontier image is expanded to its twenty writes. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.Pool
open AspisRefine.Payment.Codecs
open aspis_statement.pool_v1.incremental_merkle
attribute [local irreducible] frontierImage digestEncoderBytes

 theorem frontier_range3 (a : Frontier12) (bytes : Array U8 688#usize) (lo hi : Usize)
    (order : lo.val ≤ hi.val) (bound : hi.val ≤ 48) :
    rangeSlice2 (Array.to_slice (frontierImage a bytes)) lo hi =
      rangeSlice2 (Array.to_slice bytes) lo hi := by
  have h1 : bytes.val.length = 688 := by simp
  have h2 : (frontierImage a bytes).val.length = 688 := by simp
  have last : hi.val ≤ 688 := by omega
  simp only [rangeSlice2,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.from_val,h1,h2,UScalar.le_equiv,order,last,and_self,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val] using frontier_image_header_slice a bytes lo.val hi.val order bound

 theorem frontier_take3 (a : Frontier12) (bytes : Array U8 688#usize) (hi : Usize)
    (bound : hi.val ≤ 48) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (frontierImage a bytes)) {«end» := hi} =
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice bytes) {«end» := hi} := by
  have h1 : bytes.val.length = 688 := by simp
  have h2 : (frontierImage a bytes).val.length = 688 := by simp
  have last : hi.val ≤ 688 := by omega
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    Array.to_slice,Slice.length,Slice.from_val,h1,h2,last,ite_true]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val,List.slice,Nat.sub_zero,List.drop_zero] using
    frontier_image_header_slice a bytes 0 hi.val (by omega) bound

 theorem frontier_byte3 (a : Frontier12) (bytes : Array U8 688#usize) (i : Usize)
    (bound : i.val < 48) :
    Slice.index_usize (Array.to_slice (frontierImage a bytes)) i =
      Slice.index_usize (Array.to_slice bytes) i := by
  have h1 : bytes.val.length = 688 := by simp
  have h2 : (frontierImage a bytes).val.length = 688 := by simp
  have small : i.val < 688 := by omega
  have before := frontier_image_prefix a bytes i.val bound
  simp only [Slice.index_usize,Slice.getElem?_Usize_eq,Array.to_slice,Slice.from_val,
    List.getElem?_eq_getElem,h1,h2,small]
  simpa only [Array.getElem!_Nat_eq,getElem!_pos,small,h1,h2] using congrArg Result.ok before

 theorem tree_header_parts3 (tree : Tree12) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (treeHeader3 tree)) {«end» := 4#usize} = .ok (Array.to_slice POOL_V1_TREE_STATE_MAGIC) ∧
    Slice.index_usize (Array.to_slice (treeHeader3 tree)) (4#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice (treeHeader3 tree)) (5#usize) = .ok (20#u8) ∧
    Slice.index_usize (Array.to_slice (treeHeader3 tree)) (6#usize) = .ok (3#u8) ∧
    Slice.index_usize (Array.to_slice (treeHeader3 tree)) (7#usize) = .ok (1#u8) ∧
    rangeSlice2 (Array.to_slice (treeHeader3 tree)) (8#usize) (16#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index)) ∧
    rangeSlice2 (Array.to_slice (treeHeader3 tree)) (16#usize) (48#usize) =
      .ok (Array.to_slice (digestEncoderBytes tree.root)) := by
  repeat' apply And.intro
  all_goals simp [-List.reduceReplicate,rangeSlice2,core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    treeHeader3,List.slice,Array.to_slice,Array.repeat,Slice.eq_iff,List.take_append,List.drop_append,
    POOL_V1_TREE_STATE_MAGIC,Slice.index_usize]

 theorem tree_parts3 (tree : Tree12) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (Array.to_slice (treeImage3 tree)) {«end» := 4#usize} = .ok (Array.to_slice POOL_V1_TREE_STATE_MAGIC) ∧
    Slice.index_usize (Array.to_slice (treeImage3 tree)) (4#usize) = .ok (1#u8) ∧
    Slice.index_usize (Array.to_slice (treeImage3 tree)) (5#usize) = .ok (20#u8) ∧
    Slice.index_usize (Array.to_slice (treeImage3 tree)) (6#usize) = .ok (3#u8) ∧
    Slice.index_usize (Array.to_slice (treeImage3 tree)) (7#usize) = .ok (1#u8) ∧
    rangeSlice2 (Array.to_slice (treeImage3 tree)) (8#usize) (16#usize) =
      .ok (Array.to_slice (core.num.U64.to_le_bytes tree.next_leaf_index)) ∧
    rangeSlice2 (Array.to_slice (treeImage3 tree)) (16#usize) (48#usize) =
      .ok (Array.to_slice (digestEncoderBytes tree.root)) := by
  obtain ⟨magic,version,depth,hash,encoding,index,root⟩ := tree_header_parts3 tree
  unfold treeImage3
  refine ⟨(frontier_take3 _ _ _ (by scalar_tac)).trans magic,
    (frontier_byte3 _ _ _ (by scalar_tac)).trans version,
    (frontier_byte3 _ _ _ (by scalar_tac)).trans depth,
    (frontier_byte3 _ _ _ (by scalar_tac)).trans hash,
    (frontier_byte3 _ _ _ (by scalar_tac)).trans encoding,
    (frontier_range3 _ _ _ _ (by scalar_tac) (by scalar_tac)).trans index,
    (frontier_range3 _ _ _ _ (by scalar_tac) (by scalar_tac)).trans root⟩

 theorem tree_size3 : POOL_V1_TREE_STATE_ACCOUNT_BYTES = .ok (688#usize) := by
  unfold POOL_V1_TREE_STATE_ACCOUNT_BYTES POOL_V1_TREE_STATE_HEADER_BYTES
    aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  rw [AspisRefine.Parser.usize_mul_result (32#usize) (20#usize) (640#usize) (by scalar_tac)]
  simp only [bind_ok]
  exact AspisRefine.Parser.usize_add_result _ _ _ (by scalar_tac)

#print axioms frontier_range3
#print axioms frontier_take3
#print axioms frontier_byte3
#print axioms tree_header_parts3
#print axioms tree_parts3
#print axioms tree_size3
end AspisRefine.PoolHash3
end
