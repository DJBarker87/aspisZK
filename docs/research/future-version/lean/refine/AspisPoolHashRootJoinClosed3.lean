import AspisPoolHashRootJoin3
import AspisPoolHashValidate3

/-! Reconstruction and validation join at the first non-carry level.
Canonical digests do not imply the empty-chain premise. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem reconstruction_prefix3 (n : U64) (frontier : Frontier12) (empty : EmptyRoots12)
    (l : Nat) (bound : l ≤ 20) (chain : EmptyChain3 empty)
    (zeros : ∀ i < l, bitNat3 n.val i = 0) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      ⟨index3 0 (by decide),index3 20 (by decide)⟩ n frontier empty (emptyAt3 empty 0) =
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      ⟨index3 l bound,index3 20 (by decide)⟩ n frontier empty (emptyAt3 empty l) := by
  rw [reconstruct_loop_frame3,reconstruct_loop_frame3]
  let states : Fin (l+1) → core.ops.range.Range Usize × Digest12 := fun i =>
    (⟨index3 i.val (by omega),index3 20 (by decide)⟩,emptyAt3 empty i.val)
  exact loop_prefix_fin3 (reconstructBody3 n frontier empty) l states (by
    intro i
    exact reconstruct_empty_body3 n frontier empty i.val (by omega) chain (zeros i.val i.isLt))

theorem reconstruction_join3 (tree : Tree12) (empty : EmptyRoots12) (level : Usize)
    (hn : tree.next_leaf_index.val < 2^20) (hl : level.val ≤ 20)
    (chain : EmptyChain3 empty) (zeros : ∀ i < level.val, bitNat3 tree.next_leaf_index.val i = 0) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level tree empty (0#usize) =
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level tree empty level := by
  obtain ⟨capacity,cap,value⟩ := spec_result capacity3
  have low : ¬tree.next_leaf_index ≥ capacity := by scalar_tac
  have le : ¬level > aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    scalar_tac
  have zle : ¬(0#usize) > aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    scalar_tac
  have depth : aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH = index3 20 (by decide) := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    apply UScalar.eq_of_val_eq
    simp only [index_val3,UScalar.ofNatCore_val_eq]
  have idx : index3 level.val hl = level := by apply UScalar.eq_of_val_eq; exact index_val3 _ _
  have zeroIdx : index3 0 (by decide) = (0#usize) := by
    apply UScalar.eq_of_val_eq
    simp only [index_val3,UScalar.ofNatCore_val_eq]
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
  simp only [cap,bind_ok,low,ite_false,zle,le,empty_read_level3 empty (0#usize) (by scalar_tac),
    empty_read_level3 empty level hl]
  have join := reconstruction_prefix3 tree.next_leaf_index tree.frontier empty level.val hl chain zeros
  rw [idx,zeroIdx,←depth] at join
  simp only [UScalar.ofNatCore_val_eq]
  rw [join]

#print axioms reconstruction_prefix3
#print axioms reconstruction_join3
end AspisRefine.PoolHash3
end
