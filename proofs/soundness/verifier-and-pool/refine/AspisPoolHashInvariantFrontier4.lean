import AspisPoolHashInvariantStep4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix19
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open AspisRefine.Payment.Codecs AspisRefine.Pool
attribute [local irreducible] frontierImage frontierAt digestEncoderBytes

 theorem invariant_frontier_suffix4 (tree : Tree12) (empty : EmptyRoots12)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (canonical : CanonicalNodes12 tree.frontier) (state : Frontier12) (i : Usize) (hi : i.val ≤ 20)
    (previous : ∀ j : Fin 20, j.val < i.val → state[j.val]! = tree.frontier[j.val]!) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop (Array.to_slice (treeImage3 tree)) tree.next_leaf_index state 0#u8 i =
      .ok (tree.frontier,0#u8) := by
  have hs : state.val.length = 20 := by simp
  have ha : tree.frontier.val.length = 20 := by simp
  by_cases small : i.val < 20
  · have next := (frontier_indices i small).2.2.2
    have node : CanonicalWords11 (frontierAt tree.frontier ⟨i.val,small⟩) := by
      apply canonical
      unfold frontierAt
      exact List.getElem_mem _
    unfold pair_forest.decode_lane_bytes_from_program_invariant_v1_loop
    rw [loop.eq_1]
    dsimp only
    rw [invariant_frontier_step4 tree empty emptyOk shape state i small node,bind_ok]
    dsimp only
    change pair_forest.decode_lane_bytes_from_program_invariant_v1_loop (Array.to_slice (treeImage3 tree)) tree.next_leaf_index
      (Aeneas.Std.Array.set state i (frontierAt tree.frontier ⟨i.val,small⟩)) 0#u8 (Usize.wrapping_add i (1#usize)) = _
    apply invariant_frontier_suffix4 tree empty emptyOk shape canonical _ _ (by omega)
    intro j hj
    by_cases same : i.val = j.val
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨same,by change j.val < state.val.length; omega⟩]
      unfold frontierAt
      simp only [Array.getElem!_Nat_eq]
      have bound : j.val < tree.frontier.val.length := by omega
      simpa only [same,getElem!_pos,bound]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
      exact previous j (by omega)
  · have equal : state = tree.frontier := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · rw [hs,ha]
      · intro j hj hj'
        have eq := previous ⟨j,by omega⟩ (by omega)
        simpa only [Array.getElem!_Nat_eq,getElem!_pos,hj,hj'] using eq
    subst state
    have hlt : ¬ i < aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH := by
      unfold aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
      scalar_tac
    unfold pair_forest.decode_lane_bytes_from_program_invariant_v1_loop
    rw [loop.eq_1]
    dsimp only
    unfold pair_forest.decode_lane_bytes_from_program_invariant_v1_loop.body
    simp only [ite_true,hlt,ite_false,bind_ok]
termination_by 20-i.val
decreasing_by
  have next := (frontier_indices i small).2.2.2
  omega


theorem invariant_frontier4 : InvariantFrontierGoal19 := by
  intro tree empty emptyOk canonical shape
  apply invariant_frontier_suffix4 tree empty emptyOk shape canonical _ 0#usize (by scalar_tac)
  intro j hj
  scalar_tac

#print axioms invariant_frontier_suffix4
#print axioms invariant_frontier4
end AspisRefine.PoolHash4
end
