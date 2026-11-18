import AspisPoolHashMasterDecode3
import AspisPaymentFrontierInverse

/-! The tree writer shares the existing symbolic frontier writer. The tree
reader is proved by a prefix invariant, with one canonical digest per step. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash2 AspisRefine.Pool
open AspisRefine.Payment.Codecs
open aspis_statement.pool_v1.incremental_merkle
attribute [local irreducible] frontierImage frontierAt digestEncoderBytes

 theorem tree_frontier_body3
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Digest12))
    (bytes : Array U8 688#usize) :
    IncrementalMerkleTreeV1.encode_with_empty_roots_loop.body iter bytes =
      aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body iter bytes := by
  have mul (j : Usize) : Usize.wrapping_mul j (32#usize) = Usize.wrapping_mul (32#usize) j := by
    apply UScalar.eq_of_val_eq
    simp only [Usize.wrapping_mul_val_eq,Nat.mul_comm]
  unfold IncrementalMerkleTreeV1.encode_with_empty_roots_loop.body
    aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop.body
    POOL_V1_TREE_STATE_HEADER_BYTES
  simp only [mul]

 theorem tree_frontier_loop3
    (iter : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Digest12))
    (bytes : Array U8 688#usize) :
    IncrementalMerkleTreeV1.encode_with_empty_roots_loop iter bytes =
      aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop iter bytes := by
  unfold IncrementalMerkleTreeV1.encode_with_empty_roots_loop
    aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1_loop
  apply congrArg (fun body => loop body (iter,bytes))
  funext state
  exact tree_frontier_body3 state.1 state.2

 theorem tree_frontier_image3 (a : Frontier12) (bytes : Array U8 688#usize) :
    IncrementalMerkleTreeV1.encode_with_empty_roots_loop (frontierIter a (0#usize)) bytes =
      .ok (frontierImage a bytes) :=
  (tree_frontier_loop3 _ bytes).trans (frontier_encode_image a bytes)

 theorem tree_frontier_step3 (a : Frontier12) (bytes : Array U8 688#usize)
    (state : Frontier12) (i : Usize) (hi : i.val < 20)
    (canonical : CanonicalWords11 (frontierAt a ⟨i.val,hi⟩)) :
    decode_tree_image_unvalidated_loop.body (Array.to_slice (frontierImage a bytes)) state true i =
      .ok (.cont (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,hi⟩),true,Usize.wrapping_add i (1#usize))) := by
  have hlt : i < aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
    unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
    scalar_tac
  have mul : Usize.wrapping_mul i (32#usize) = Usize.wrapping_mul (32#usize) i := by
    apply UScalar.eq_of_val_eq
    simp only [Usize.wrapping_mul_val_eq,Nat.mul_comm]
  have update : Array.update state i (frontierAt a ⟨i.val,hi⟩) =
      .ok (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,hi⟩)) := by
    simp [Array.update,hi]
    rfl
  unfold decode_tree_image_unvalidated_loop.body POOL_V1_TREE_STATE_HEADER_BYTES
  simp only [ite_true,hlt,lift,bind_ok,mul,frontier_block_read a bytes i hi,
    shared_array_slice2,core.result.Result.unwrap,decode_encoded2 _ canonical,update]
  rfl

 theorem tree_frontier_suffix3 (a : Frontier12) (bytes : Array U8 688#usize)
    (canonical : CanonicalNodes12 a) (state : Frontier12) (i : Usize) (hi : i.val ≤ 20)
    (previous : ∀ j : Fin 20, j.val < i.val → state[j.val]! = a[j.val]!) :
    decode_tree_image_unvalidated_loop (Array.to_slice (frontierImage a bytes)) state true i =
      .ok (a,true) := by
  have hs : state.val.length = 20 := by simp
  have ha : a.val.length = 20 := by simp
  by_cases small : i.val < 20
  · have next := (frontier_indices i small).2.2.2
    have node : CanonicalWords11 (frontierAt a ⟨i.val,small⟩) := by
      apply canonical
      unfold frontierAt
      exact List.getElem_mem _
    unfold decode_tree_image_unvalidated_loop
    rw [loop.eq_1]
    dsimp only
    rw [tree_frontier_step3 a bytes state i small node,bind_ok]
    dsimp only
    change decode_tree_image_unvalidated_loop (Array.to_slice (frontierImage a bytes))
      (Aeneas.Std.Array.set state i (frontierAt a ⟨i.val,small⟩)) true (Usize.wrapping_add i (1#usize)) = _
    apply tree_frontier_suffix3 a bytes canonical _ _ (by omega)
    intro j hj
    by_cases same : i.val = j.val
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨same,by change j.val < state.val.length; omega⟩]
      unfold frontierAt
      simp only [Array.getElem!_Nat_eq]
      have bound : j.val < a.val.length := by omega
      simpa only [same,getElem!_pos,bound]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
      exact previous j (by omega)
  · have equal : state = a := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · rw [hs,ha]
      · intro j hj hj'
        have eq := previous ⟨j,by omega⟩ (by omega)
        simpa only [Array.getElem!_Nat_eq,getElem!_pos,hj,hj'] using eq
    subst state
    have hlt : ¬ i < aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH := by
      unfold aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH
      scalar_tac
    unfold decode_tree_image_unvalidated_loop
    rw [loop.eq_1]
    dsimp only
    unfold decode_tree_image_unvalidated_loop.body
    simp only [ite_true,hlt,ite_false,bind_ok]
termination_by 20-i.val
decreasing_by
  have next := (frontier_indices i small).2.2.2
  omega

 theorem tree_frontier_decode3 (a : Frontier12) (bytes : Array U8 688#usize)
    (canonical : CanonicalNodes12 a) (state : Frontier12) :
    decode_tree_image_unvalidated_loop (Array.to_slice (frontierImage a bytes)) state true (0#usize) =
      .ok (a,true) := by
  apply tree_frontier_suffix3 a bytes canonical state (0#usize) (by scalar_tac)
  intro j hj
  scalar_tac

#print axioms tree_frontier_body3
#print axioms tree_frontier_loop3
#print axioms tree_frontier_image3
#print axioms tree_frontier_step3
#print axioms tree_frontier_suffix3
#print axioms tree_frontier_decode3
end AspisRefine.PoolHash3
end
