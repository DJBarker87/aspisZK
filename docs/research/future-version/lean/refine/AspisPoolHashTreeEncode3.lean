import AspisPoolHashTreeFrontier3

/-! The tree header is written symbolically, then joined to the frontier
writer by its existing loop theorem. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.Pool
open AspisRefine.Payment.Codecs
open aspis_statement.pool_v1.incremental_merkle

 def treeHeader3 (tree : Tree12) : Array U8 688#usize :=
  Array.make 688#usize
    ([65#u8,83#u8,80#u8,84#u8,1#u8,20#u8,3#u8,1#u8] ++
      (core.num.U64.to_le_bytes tree.next_leaf_index).val ++
      (digestEncoderBytes tree.root).val ++ List.replicate 640 (0#u8)) (by simp [-List.reduceReplicate])

 def treeImage3 (tree : Tree12) : Array U8 688#usize :=
  frontierImage tree.frontier (treeHeader3 tree)

 theorem tree_encode3 (tree : Tree12) (empty : EmptyRoots12)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ())) :
    IncrementalMerkleTreeV1.encode_with_empty_roots tree empty = .ok (.Ok (treeImage3 tree)) := by
  have hs : IncrementalMerkleTreeV1.encode_with_empty_roots tree empty
      ⦃ fun out => out = .Ok (treeImage3 tree) ⦄ := by
    unfold IncrementalMerkleTreeV1.encode_with_empty_roots
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    rw [cast20_3,digest_encoder_returns]
    simp only [lift,bind_ok,core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    have header : index_mut_back2 s8 = treeHeader3 tree := by
      apply Aeneas.Std.Array.ext
      simp_all only [Array.set_val_eq]
      simp [-List.reduceReplicate,treeHeader3,Array.make,Array.repeat,Array.to_slice,List.setSlice!,
        List.take_append,List.drop_append,List.take_take,List.append_assoc,
        POOL_V1_TREE_STATE_MAGIC,POOL_V1_TREE_STATE_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,replicate_set_head3]
      simp only [List.take_of_length_le (by simp : (core.num.U64.to_le_bytes tree.next_leaf_index).val.length ≤ 8),
        List.take_of_length_le (by simp : (digestEncoderBytes tree.root).val.length ≤ 32)]
    have image := tree_frontier_image3 tree.frontier (treeHeader3 tree)
    simp only [frontierIter,UScalar.ofNatCore_val_eq] at image
    rw [header,image]
    simp only [bind_ok,spec_ok,treeImage3]
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms tree_encode3
end AspisRefine.PoolHash3
end
