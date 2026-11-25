import ColumnRead
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_copy_builder
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

theorem path_cur_read w p out
    (h : core.array.from_fn 24#usize
      path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328 (w,p) = ok out) :
    ∀ l : Usize, l.val < 24 → tree_cur_r w p l = ok out[l.val]! := by
  have reads : ∀ j, j < (24#usize).val → ∀ l : Usize,
      l.val = j → tree_cur_r w p l = ok out[j]! := by
    apply from_fn_indexed 24#usize
      path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328
      (fun j d => ∀ l : Usize, l.val = j → tree_cur_r w p l = ok d)
      (fun c => c = (w,p)) (w,p) out rfl ?_ h
    intro c i x c' hc hi hh
    subst c
    simp only [path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328,
      path_arrays.closure.Insts.CoreOpsFunctionFnMutTupleUsizeArrayU328.call_mut] at hh
    obtain ⟨a,ha,hh⟩ := I1.bind_returns _ _ _ hh
    cases Result.ok_injective hh
    refine ⟨?_, rfl⟩
    intro l he
    have ei : l = i := UScalar.eq_of_val_eq he
    rw [ei]
    exact ha
  intro l hl
  exact reads l.val hl l rfl

/-- The current array returned by this path_arrays execution records each
actual symbolic tree_cur_r result, without unfolding a tree recurrence. -/
theorem path_arrays_current_read w p cur left right
    (h : path_arrays w p = ok (cur,left,right)) :
    ∀ l : Usize, l.val < 24 → tree_cur_r w p l = ok cur[l.val]! := by
  unfold path_arrays at h
  obtain ⟨a,ha,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨lr,_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨left',_,h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨right',_,h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  exact path_cur_read w p cur ha

#print axioms path_arrays_current_read
end I2
