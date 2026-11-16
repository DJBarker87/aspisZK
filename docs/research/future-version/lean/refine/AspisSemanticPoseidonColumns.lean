import AspisSemanticPoseidonColumnCell
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase
open aspis_statement.state_only_poseidon

/-- Complete inner array loop for one column's four raw limbs. -/
theorem state_external_column_loop (state : Array aspis_core.field.QM31 16#usize) (output : Usize)
    (ho : output.val < 4) (a : Array U64 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
        (state,output) a i = .ok b ∧
      (∀ j, (arrayAt b j).val = if i.val ≤ j.val then
        stateColumnNat state ⟨output.val,ho⟩ j else (arrayAt a j).val) := by
  by_cases hi : i.val < 4
  · obtain ⟨raw,hr,er,br⟩ := state_external_column_cell state output i ho hi
    obtain ⟨a',hu,eu⟩ := state_array_update a i raw (by scalar_tac)
    have inc := state_small_increment i (by omega)
    obtain ⟨b,hb,eb⟩ := state_external_column_loop state output ho a' (Usize.wrapping_add i 1#usize)
    refine ⟨b,?_,?_⟩
    · have hbody : aspis_statement.array_from_fn_copy_loop.body
          external_linear_lazy.closure.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU64
          (state,output) a i = .ok (.cont ((state,output),a',Usize.wrapping_add i 1#usize)) := by
        simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
          show i < 4#usize from hi,ite_true,hr,bind_ok,hu,lift]
      unfold aspis_statement.array_from_fn_copy_loop; rw [loop.eq_1]
      simp only [uncurry,hbody,bind_ok]
      exact hb
    · intro j
      rw [eb,inc,eu]
      by_cases hj : j.val=i.val
      · have ej : j = ⟨i.val,by scalar_tac⟩ := Fin.ext hj
        rw [ej]
        simp only [show ¬i.val+1 ≤ i.val from by omega,ite_false,ite_true,le_refl]
        exact er
      · have hh : (i.val+1 ≤ j.val) ↔ (i.val ≤ j.val) := by omega
        simp only [hh,if_neg hj]
  · refine ⟨a,?_,?_⟩
    · unfold aspis_statement.array_from_fn_copy_loop; rw [loop.eq_1]
      simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
        show ¬i < 4#usize from hi,ite_false,bind_ok]
    · intro j
      have hj : j.val < 4 := by have := j.isLt; scalar_tac
      simp only [if_neg (by omega : ¬i.val ≤ j.val)]
termination_by 4-i.val
decreasing_by have := state_small_increment i (by omega); omega


/-- Complete source closure constructing one raw column array. -/
theorem state_external_column (state : Array aspis_core.field.QM31 16#usize)
    (c : Usize) (hc : c.val < 4) :
    ∃ a, external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut
        state c = .ok (a,state) ∧
      ∀ j, (arrayAt a j).val = stateColumnNat state ⟨c.val,hc⟩ j := by
  obtain ⟨a,ha,ea⟩ := state_external_column_loop state c hc (Array.repeat 4#usize 0#u64) 0#usize
  refine ⟨a,?_,?_⟩
  · simp only [external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644.call_mut,
      aspis_statement.array_from_fn_copy,ha,bind_ok]
  · intro j; simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true] using ea j

/-- Complete outer array loop, preserving exact raw limbs in every column. -/
theorem state_external_columns_loop (state : Array aspis_core.field.QM31 16#usize)
    (a : Array (Array U64 4#usize) 4#usize) (i : Usize) :
    ∃ b, aspis_statement.array_from_fn_copy_loop
        external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        state a i = .ok b ∧
      (∀ c j, (arrayAt (arrayAt b c) j).val = if i.val ≤ c.val then
        stateColumnNat state ⟨c.val,by have := c.isLt; scalar_tac⟩ j
        else (arrayAt (arrayAt a c) j).val) := by
  by_cases hi : i.val < 4
  · obtain ⟨raw,hr,er⟩ := state_external_column state i hi
    obtain ⟨a',hu,eu⟩ := state_array_update a i raw (by scalar_tac)
    have inc := state_small_increment i (by omega)
    obtain ⟨b,hb,eb⟩ := state_external_columns_loop state a' (Usize.wrapping_add i 1#usize)
    refine ⟨b,?_,?_⟩
    · have hbody : aspis_statement.array_from_fn_copy_loop.body
          external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
          state a i = .ok (.cont (state,a',Usize.wrapping_add i 1#usize)) := by
        simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
          show i < 4#usize from hi,ite_true,hr,bind_ok,hu,lift]
      unfold aspis_statement.array_from_fn_copy_loop; rw [loop.eq_1]
      simp only [uncurry,hbody,bind_ok]
      exact hb
    · intro c j
      rw [eb,inc,eu]
      by_cases hj : c.val=i.val
      · have ej : c = ⟨i.val,by scalar_tac⟩ := Fin.ext hj
        rw [ej]
        simp only [show ¬i.val+1 ≤ i.val from by omega,ite_false,ite_true,le_refl]
        exact er j
      · have hh : (i.val+1 ≤ c.val) ↔ (i.val ≤ c.val) := by omega
        simp only [hh,if_neg hj]
  · refine ⟨a,?_,?_⟩
    · unfold aspis_statement.array_from_fn_copy_loop; rw [loop.eq_1]
      simp only [aspis_statement.array_from_fn_copy_loop.body,uncurry,
        show ¬i < 4#usize from hi,ite_false,bind_ok]
    · intro c j
      have hc : c.val < 4 := by have := c.isLt; scalar_tac
      simp only [if_neg (by omega : ¬i.val ≤ c.val)]
termination_by 4-i.val
decreasing_by have := state_small_increment i (by omega); omega

/-- All sixteen raw sums, constructed by the actual nested source loops. -/
theorem state_external_columns (state : Array aspis_core.field.QM31 16#usize) :
    ∃ b : Array (Array U64 4#usize) 4#usize, aspis_statement.array_from_fn_copy 4#usize
        (Array.Insts.CoreMarkerCopy 4#usize core.marker.CopyU64)
        external_linear_lazy.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU644
        (Array.repeat 4#usize 0#u64) state = .ok b ∧
      (∀ c j, (arrayAt (arrayAt b c) j).val =
        stateColumnNat state ⟨c.val,by have := c.isLt; scalar_tac⟩ j) := by
  obtain ⟨b,hb,eb⟩ := state_external_columns_loop state
    (Array.repeat 4#usize (Array.repeat 4#usize 0#u64)) 0#usize
  refine ⟨b,hb,?_⟩
  intro c j
  simpa only [show (0#usize).val=0 from by scalar_tac,Nat.zero_le,ite_true] using eb c j

#print axioms state_external_column_loop
#print axioms state_external_column
#print axioms state_external_columns_loop
#print axioms state_external_columns
end AspisRefine.Semantic
