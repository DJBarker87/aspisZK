import AspisPoolHashTreeLoops2

/-! Success of the reconstruction wrapper, using the symbolic loop theorem.
This does not equate reconstructions started at different levels. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std Aeneas.Std.WP AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

@[step] theorem capacity3 : POOL_V1_LEAF_CAPACITY ⦃ fun n => n.val = 2^20 ⦄ := by
  unfold POOL_V1_LEAF_CAPACITY aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  step*

@[step] theorem reconstruct3 (tree : Tree12) (empty : EmptyRoots12) (level : Usize)
    (hn : tree.next_leaf_index.val < 2^20) (hl : level.val ≤ 20)
    (hf : CanonicalNodes12 tree.frontier) (he : CanonicalNodes12 empty) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level tree empty level
      ⦃ fun r => ∃ root, r = .Ok root ∧ CanonicalWords11 root ⦄ := by
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
  unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
  step*
  apply spec_bind (node_index empty level he (by scalar_tac))
  intro node hc
  apply spec_bind (reconstruct_loop ⟨level,20#usize⟩ tree.next_leaf_index tree.frontier empty node rfl hl hf he hc)
  intro root hr
  exact ⟨root,rfl,hr⟩

#print axioms capacity3
#print axioms reconstruct3
end AspisRefine.PoolHash3
end
