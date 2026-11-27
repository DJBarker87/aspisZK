import AspisPoolHashCheckpointReadStep4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix18 AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts

theorem checkpoint_read_suffix4 (c : Checkpoint18) (state : Array U64 8#usize) (i : Usize) (hi : i.val ≤ 8)
    (previous : ∀ j : Fin 8, j.val < i.val → state[j.val]! = c.lane_sequences[j.val]!) :
    lane_sequences_at_loop (Array.to_slice (checkpointImage4 c)) 112#usize state i =
      .ok c.lane_sequences := by
  have hs : state.val.length = 8 := by simp
  have ha : c.lane_sequences.val.length = 8 := by simp
  by_cases small : i.val < 8
  · have next := (sequence_indices4 i small).2.2.2
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    rw [checkpoint_read_cell4 c state i small,bind_ok]
    dsimp only
    change lane_sequences_at_loop (Array.to_slice (checkpointImage4 c)) 112#usize
      (Aeneas.Std.Array.set state i c.lane_sequences[i.val]!) (Usize.wrapping_add i (1#usize)) = _
    apply checkpoint_read_suffix4 c _ _ (by omega)
    intro j hj
    by_cases same : i.val = j.val
    · rw [Array.getElem!_Nat_set_eq _ _ _ _ ⟨same,by change j.val < state.val.length; omega⟩]
      simp only [Array.getElem!_Nat_eq]
      have bound : j.val < c.lane_sequences.val.length := by omega
      simpa only [same,getElem!_pos,bound]
    · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
      exact previous j (by omega)
  · have equal : state = c.lane_sequences := by
      apply Aeneas.Std.Array.ext
      apply List.ext_getElem
      · rw [hs,ha]
      · intro j hj hj'
        have eq := previous ⟨j,by omega⟩ (by omega)
        simpa only [Array.getElem!_Nat_eq,getElem!_pos,hj,hj'] using eq
    subst state
    have hlt : ¬ i < 8#usize := by
      scalar_tac
    unfold lane_sequences_at_loop
    rw [loop.eq_1]
    dsimp only
    unfold lane_sequences_at_loop.body POOL_V1_PAIR_FOREST_LANE_COUNT
    simp only [ite_true,hlt,ite_false,bind_ok]
termination_by 8-i.val
decreasing_by
  have next := (sequence_indices4 i small).2.2.2
  omega

theorem checkpoint_sequences4 (c : Checkpoint18) :
    lane_sequences_at (Array.to_slice (checkpointImage4 c)) 112#usize = .ok c.lane_sequences := by
  apply checkpoint_read_suffix4 c _ 0#usize (by scalar_tac)
  intro j hj
  scalar_tac

#print axioms checkpoint_read_suffix4
#print axioms checkpoint_sequences4
end AspisRefine.PoolHash4
end
