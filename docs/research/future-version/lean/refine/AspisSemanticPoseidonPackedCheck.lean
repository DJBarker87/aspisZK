import AspisSemanticPoseidonPackedMatrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open aspis_statement.state_only_poseidon

/-- The exact source's bound constant, with checked multiplication. -/
theorem state_packed_bound_constant : EXTERNAL_LOCAL_LIMB_MODULUS_BOUND = .ok 15032385529#u64 := by
  simp [EXTERNAL_LOCAL_LIMB_MODULUS_BOUND,aspis_core.field.P,UScalar.cast,lift,bind_ok]
  rfl

/-- The actual bound-inspection inner loop terminates on every raw matrix. -/
theorem state_packed_check_inner (a : Array (Array U64 4#usize) 4#usize)
    (flag : Bool) (o i : Usize) (ho : o.val < 4) :
    ∃ b, external_local_packed_raw_loop0_loop0 a flag o i = .ok b := by
  by_cases hi : i.val < 4
  · let v := arrayAt (arrayAt a ⟨o.val,by scalar_tac⟩) ⟨i.val,by scalar_tac⟩
    let next := flag && decide (v < 15032385529#u64)
    obtain ⟨b,hb⟩ := state_packed_check_inner a next o (Usize.wrapping_add i 1#usize) ho
    refine ⟨b,?_⟩
    have hbody : external_local_packed_raw_loop0_loop0.body a o flag i =
        .ok (.cont (next,Usize.wrapping_add i 1#usize)) := by
      simp only [external_local_packed_raw_loop0_loop0.body,show i < 4#usize from hi,ite_true,
        array_index_at a o (by scalar_tac),
        array_index_at (arrayAt a ⟨o.val,by scalar_tac⟩) i (by scalar_tac),
        state_packed_bound_constant,lift,bind_ok]
      rfl
    unfold external_local_packed_raw_loop0_loop0; rw [loop.eq_1]
    simp only [uncurry,hbody,bind_ok]; exact hb
  · refine ⟨flag,?_⟩
    unfold external_local_packed_raw_loop0_loop0; rw [loop.eq_1]
    simp only [uncurry,external_local_packed_raw_loop0_loop0.body,show ¬i < 4#usize from hi,
      ite_false,bind_ok]
termination_by 4-i.val
decreasing_by have := state_small_increment i (by omega); omega

/-- The complete emitted bound inspection returns unit, as its source specifies. -/
theorem state_packed_check (a : Array (Array U64 4#usize) 4#usize)
    (flag : Bool) (o : Usize) : external_local_packed_raw_loop0 a flag o = .ok () := by
  by_cases ho : o.val < 4
  · obtain ⟨b,hb⟩ := state_packed_check_inner a flag o 0#usize ho
    have hn := state_packed_check a b (Usize.wrapping_add o 1#usize)
    have hbody : external_local_packed_raw_loop0.body a flag o =
        .ok (.cont (b,Usize.wrapping_add o 1#usize)) := by
      simp only [external_local_packed_raw_loop0.body,show o < 4#usize from ho,ite_true,hb,lift,bind_ok]
    unfold external_local_packed_raw_loop0; rw [loop.eq_1]
    simp only [uncurry,hbody,bind_ok]; exact hn
  · unfold external_local_packed_raw_loop0; rw [loop.eq_1]
    simp only [uncurry,external_local_packed_raw_loop0.body,show ¬o < 4#usize from ho,ite_false,bind_ok]
termination_by 4-o.val
decreasing_by have := state_small_increment o (by omega); omega

#print axioms state_packed_bound_constant
#print axioms state_packed_check_inner
#print axioms state_packed_check
end AspisRefine.Semantic
