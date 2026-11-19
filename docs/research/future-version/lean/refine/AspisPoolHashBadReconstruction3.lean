import AspisPoolHashBadCarry3

/-! The two reconstruction starts have separate symbolic traces. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem reconstruct_loop_image3 (tree : Tree12) (empty : EmptyRoots12) (i : Nat) (bound : i ≤ 20)
    (nb : tree.next_leaf_index.val < 2^20) (out : Digest12)
    (image : IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      ⟨index3 i bound,index3 20 (by decide)⟩ tree.next_leaf_index tree.frontier empty (emptyAt3 empty i) = .ok out) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level tree empty (index3 i bound) = .ok (.Ok out) := by
  obtain ⟨cap,capacity,value⟩ := spec_result capacity3
  have low : ¬tree.next_leaf_index ≥ cap := by scalar_tac
  have level : ¬index3 i bound > aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    simp only [gt_iff_lt,UScalar.lt_equiv,UScalar.ofNatCore_val_eq,index_val3]
    omega
  have depth : aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH = index3 20 (by decide) := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    apply UScalar.eq_of_val_eq
    simp only [UScalar.ofNatCore_val_eq,index_val3]
  rw [depth] at level
  unfold IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level
  simp only [capacity,bind_ok,low,ite_false,level,empty_read3 empty i bound,depth,image]

theorem bad_append_root_loop3 (h : Nat → Digest12) (bad : Digest12)
    (cell : aspis_statement.pool_v1.format.pool_v1_tree_parent (h 19) (h 0) = .ok bad) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      ⟨index3 19 (by decide),index3 20 (by decide)⟩ (524288#u64) (nextFrontier3 h) (badEmpty3 h) (h 0) = .ok bad := by
  have parent : aspis_statement.pool_v1.format.pool_v1_tree_parent ((nextFrontier3 h)[19]!) (h 0) = .ok bad := by
    rw [next_frontier_at3 h 19 (by decide)]
    exact cell
  have step := reconstruct_one_step3 (524288#u64) (nextFrontier3 h) (badEmpty3 h) 19 (by decide)
    (h 0) bad (by norm_num [bitNat3,UScalar.ofNatCore_val_eq]) parent
  rw [reconstruct_loop_frame3,loop_cont3 _ _ _ step]
  exact loop_done3 _ _ _ (reconstruct_finished3 _ _ _ _)

theorem bad_validation_step3 (h : Nat → Digest12) (i : Nat) (bound : i < 20)
    (cell : aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1))) :
    reconstructBody3 (524288#u64) (nextFrontier3 h) (badEmpty3 h)
      (⟨index3 i (by omega),index3 20 (by decide)⟩,h i) =
      .ok (.cont (⟨index3 (i+1) (by omega),index3 20 (by decide)⟩,h (i+1))) := by
  by_cases small : i < 19
  · have zero : bitNat3 (524288#u64).val i = 0 := by
      simpa only [UScalar.ofNatCore_val_eq,show 2^19 = 524288 from by decide] using bit_below_pow3 19 i small
    apply reconstruct_zero_step3 _ _ _ _ bound _ _ zero
    rw [bad_empty_read3 h i (by omega)]
    simpa only [badAt3,small,ite_true] using cell
  · have last : i = 19 := by omega
    subst i
    apply reconstruct_one_step3 _ _ _ _ bound _ _ (by norm_num [bitNat3,UScalar.ofNatCore_val_eq])
    rw [next_frontier_at3 h 19 (by decide)]
    exact cell

theorem bad_validation_root_loop3 (h : Nat → Digest12)
    (cells : ∀ i < 20, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1))) :
    IncrementalMerkleTreeV1.reconstruct_nonfull_root_from_level_loop
      ⟨index3 0 (by decide),index3 20 (by decide)⟩ (524288#u64) (nextFrontier3 h) (badEmpty3 h) (h 0) = .ok (h 20) := by
  let states : Fin 21 → core.ops.range.Range Usize × Digest12 := fun i =>
    (⟨index3 i.val (by omega),index3 20 (by decide)⟩,h i.val)
  have segment := loop_prefix_fin3 (reconstructBody3 (524288#u64) (nextFrontier3 h) (badEmpty3 h)) 20 states (by
    intro i
    exact bad_validation_step3 h i.val i.isLt (cells i.val i.isLt))
  have terminal := loop_done3 (reconstructBody3 (524288#u64) (nextFrontier3 h) (badEmpty3 h))
    (⟨index3 20 (by decide),index3 20 (by decide)⟩,h 20) _ (reconstruct_finished3 _ _ _ _)
  rw [reconstruct_loop_frame3]
  exact segment.trans terminal

#print axioms reconstruct_loop_image3
#print axioms bad_append_root_loop3
#print axioms bad_validation_step3
#print axioms bad_validation_root_loop3
end AspisRefine.PoolHash3
end
