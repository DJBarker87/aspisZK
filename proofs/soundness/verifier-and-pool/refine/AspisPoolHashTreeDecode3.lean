import AspisPoolHashTreeParts3

/-! The tree image inverse is joined from the header projections and the
symbolic frontier reader. Validation remains the exact source precondition. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.Pool
open aspis_statement.pool_v1.incremental_merkle

 theorem tree_unvalidated3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (tree : Tree12) (rootCanonical : CanonicalWords11 tree.root)
    (frontierCanonical : CanonicalNodes12 tree.frontier) :
    decode_tree_image_unvalidated (Array.to_slice (treeImage3 tree)) = .ok (.Ok tree) := by
  obtain ⟨magic,version,depth,hash,encoding,index,root⟩ := tree_parts3 tree
  have rootDecode := decode_encoded2 tree.root rootCanonical
  have frontier := tree_frontier_decode3 tree.frontier (treeHeader3 tree) frontierCanonical
    (Array.repeat (20#usize) (Array.repeat (8#usize) aspis_core.field.M31.ZERO))
  change decode_tree_image_unvalidated_loop (Array.to_slice (treeImage3 tree))
    (Array.repeat (20#usize) (Array.repeat (8#usize) aspis_core.field.M31.ZERO)) true (0#usize) =
      .ok (tree.frontier,true) at frontier
  unfold decode_tree_image_unvalidated
  simp only [array_len12,tree_size3,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_TREE_STATE_VERSION,bne_self_eq_false]
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  simp only [depth,cast20_3,lift,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,
    hash,aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION,
    encoding,aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION]
  simp only [index,AspisRefine.BorrowFix10.copy_array_slice10,core.result.Result.unwrap,
    u64_bytes_roundtrip,lift,bind_ok,root,shared_array_slice2,rootDecode,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    frontier,ite_true]
  all_goals rfl

 theorem tree_decode3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (tree : Tree12) (empty : EmptyRoots12) (rootCanonical : CanonicalWords11 tree.root)
    (frontierCanonical : CanonicalNodes12 tree.frontier)
    (valid : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Ok ())) :
    IncrementalMerkleTreeV1.decode_with_empty_roots (Array.to_slice (treeImage3 tree)) empty =
      .ok (.Ok tree) := by
  unfold IncrementalMerkleTreeV1.decode_with_empty_roots ValidatedIncrementalMerkleTreeV1.decode
  rw [tree_unvalidated3 row tree rootCanonical frontierCanonical]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  unfold ValidatedIncrementalMerkleTreeV1.from_parts
  rw [valid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    ValidatedIncrementalMerkleTreeV1.into_inner]
  all_goals rfl

#print axioms tree_unvalidated3
#print axioms tree_decode3
end AspisRefine.PoolHash3
end
