import AspisPoolHashBadInputs3

/-! A nineteen-level carry trace composed from named parent cells. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle

theorem bad_carry_step3 (h : Nat → Digest12) (i : Nat) (small : i < 19)
    (cell : aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1))) :
    carryBody3 (524287#u64) (badEmpty3 h) (badFrontier3 h,h i,index3 i (by omega)) =
      .ok (.cont (badFrontier3 h,h (i+1),index3 (i+1) (by omega))) := by
  have one : bitNat3 (524287#u64).val (index3 i (by omega)).val = 1 := by
    simpa only [UScalar.ofNatCore_val_eq,index_val3,show 2^19-1 = 524287 from by decide] using mask_bit3 19 i small
  have fr : (badFrontier3 h)[(index3 i (by omega)).val]! = h i := by
    rw [index_val3,bad_frontier_at3 h i (by omega)]
    exact if_pos small
  have er : (badEmpty3 h)[(index3 i (by omega)).val]! = h i := by
    rw [index_val3,bad_empty_at3 h i (by omega)]
    exact if_pos small
  have parent : aspis_statement.pool_v1.format.pool_v1_tree_parent
      ((badFrontier3 h)[(index3 i (by omega)).val]!) (h i) = .ok (h (i+1)) := by rw [fr]; exact cell
  have body := carry_one_body3 (524287#u64) (badEmpty3 h) (badFrontier3 h) (h i) (h (i+1))
    (index3 i (by omega)) (by simp only [index_val3]; omega) one parent
  have next : Usize.wrapping_add (index3 i (by omega)) (1#usize) = index3 (i+1) (by omega) := by
    apply UScalar.eq_of_val_eq
    rw [carry_next_val3 _ (by simp only [index_val3]; omega),index_val3,index_val3]
  rw [er,←fr,nodes_set_self3 _ _ (by simp only [index_val3,UScalar.ofNatCore_val_eq]; omega),next] at body
  simpa only [fr] using body

theorem bad_carry_trace3 (h : Nat → Digest12)
    (cells : ∀ i < 19, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1))) :
    append_one_core_v1_loop (524287#u64) (badEmpty3 h) (badFrontier3 h) (h 0) (0#usize) =
      .ok (badFrontier3 h,h 19,index3 19 (by decide)) := by
  let states : Fin 20 → Frontier12 × Digest12 × Usize := fun i => (badFrontier3 h,h i.val,index3 i.val (by omega))
  have segment := loop_prefix_fin3 (carryBody3 (524287#u64) (badEmpty3 h)) 19 states (by
    intro i
    exact bad_carry_step3 h i.val i.isLt (cells i.val i.isLt))
  have stop : bitNat3 (524287#u64).val (index3 19 (by decide)).val = 0 := by
    simpa only [UScalar.ofNatCore_val_eq,index_val3,show 2^19-1 = 524287 from by decide] using mask_end_bit3 19
  have terminal := loop_done3 (carryBody3 (524287#u64) (badEmpty3 h))
    (badFrontier3 h,h 19,index3 19 (by decide)) _
    (carry_done_body3 (524287#u64) (badEmpty3 h) (badFrontier3 h) (h 19) (index3 19 (by decide))
      (Or.inr stop) (by simp only [index_val3]; omega))
  have z : index3 0 (by decide) = (0#usize) := by
    apply UScalar.eq_of_val_eq
    simp only [index_val3,UScalar.ofNatCore_val_eq]
  rw [carry_loop_frame3,←z]
  exact segment.trans terminal

#print axioms bad_carry_step3
#print axioms bad_carry_trace3
end AspisRefine.PoolHash3
end
