import AspisPoolHashCompressionFrame3

/-! Local round-body adapters consume checked scalar and linear cells.
Their hypotheses are supplied by closed generated certificates. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.PoolHash1
open aspis_statement.poseidon2

theorem initial_body_cell3 (it : core.ops.range.Range Usize) (state mixed out : State)
    (constants : Array U32 16#usize) (lt : it.start.val < it.end.val) (bound : it.end.val ≤ 20)
    (lookup : Array.index_usize EXTERNAL_INITIAL it.start = .ok constants)
    (sbox : permute_optimized_untraced_loop0_loop0 ⟨0#usize,Usize.ofNat 16 width16_bound3⟩ state constants = .ok mixed)
    (linear : external_linear_lazy mixed = .ok out) :
    permute_optimized_untraced_loop0.body it state = .ok (.cont (⟨nextSmall3 it.start (by omega),it.end⟩,out)) := by
  unfold permute_optimized_untraced_loop0.body
  simp only [range_next3 it lt bound,bind_ok,uncurry_apply_pair,lookup,sbox,linear]

theorem final_body_cell3 (it : core.ops.range.Range Usize) (state mixed out : State)
    (constants : Array U32 16#usize) (lt : it.start.val < it.end.val) (bound : it.end.val ≤ 20)
    (lookup : Array.index_usize EXTERNAL_FINAL it.start = .ok constants)
    (sbox : permute_optimized_untraced_loop0_loop0 ⟨0#usize,Usize.ofNat 16 width16_bound3⟩ state constants = .ok mixed)
    (linear : external_linear_lazy mixed = .ok out) :
    permute_optimized_untraced_loop2.body it state = .ok (.cont (⟨nextSmall3 it.start (by omega),it.end⟩,out)) := by
  unfold permute_optimized_untraced_loop2.body
  simp only [range_next3 it lt bound,bind_ok,uncurry_apply_pair,lookup,sbox_loops_same3,sbox,linear]

def firstSboxImage3 (state : State) (c : U32) : State :=
  Aeneas.Std.Array.set state (0#usize) (pow5Word3 (modWord3 ((state.val[0]'(by simp)).val+c.val)))

theorem internal_body_cell3 (it : core.ops.range.Range Usize) (state mixed out : State)
    (c : U32) (lt : it.start.val < it.end.val) (bound : it.end.val ≤ 20)
    (lookup : Array.index_usize INTERNAL it.start = .ok c)
    (stateCanonical : Canon (state.val[0]'(by simp))) (constantCanonical : Canon c)
    (image : firstSboxImage3 state c = mixed) (linear : internal_linear_lazy mixed = .ok out) :
    permute_optimized_untraced_loop1.body it state = .ok (.cont (⟨nextSmall3 it.start (by omega),it.end⟩,out)) := by
  obtain ⟨_,sg,rfl⟩ := spec_result (Array.index_usize_spec state (0#usize) (by scalar_tac))
  obtain ⟨_,ug,rfl⟩ := spec_result (Array.update_spec state (0#usize)
    (pow5Word3 (modWord3 ((state.val[0]'(by simp)).val+c.val))) (by scalar_tac))
  have update : Array.update state (0#usize)
      (pow5Word3 (modWord3 ((state.val[0]'(by simp)).val+c.val))) = .ok mixed := by
    rw [←image]
    simpa only [firstSboxImage3] using ug
  unfold permute_optimized_untraced_loop1.body
  simp only [range_next3 it lt bound,bind_ok,uncurry_apply_pair,lookup,sg,UScalar.ofNatCore_val_eq,
    add_returns3 _ _ stateCanonical constantCanonical,pow5_returns3 _ (mod_word_canonical3 _),update,linear]

theorem initial_continue3 (it next : core.ops.range.Range Usize) (state out : State)
    (step : permute_optimized_untraced_loop0.body it state = .ok (.cont (next,out))) :
    permute_optimized_untraced_loop0 it state = permute_optimized_untraced_loop0 next out := by
  unfold permute_optimized_untraced_loop0
  apply loop_cont3
  simpa only [uncurry_apply_pair] using step

theorem internal_continue3 (it next : core.ops.range.Range Usize) (state out : State)
    (step : permute_optimized_untraced_loop1.body it state = .ok (.cont (next,out))) :
    permute_optimized_untraced_loop1 it state = permute_optimized_untraced_loop1 next out := by
  unfold permute_optimized_untraced_loop1
  apply loop_cont3
  simpa only [uncurry_apply_pair] using step

theorem final_continue3 (it next : core.ops.range.Range Usize) (state out : State)
    (step : permute_optimized_untraced_loop2.body it state = .ok (.cont (next,out))) :
    permute_optimized_untraced_loop2 it state = permute_optimized_untraced_loop2 next out := by
  unfold permute_optimized_untraced_loop2
  apply loop_cont3
  simpa only [uncurry_apply_pair] using step

theorem initial_finished3 (it : core.ops.range.Range Usize) (state : State) (ge : it.end.val ≤ it.start.val) :
    permute_optimized_untraced_loop0 it state = .ok state := by
  unfold permute_optimized_untraced_loop0
  apply loop_done3
  simp only [uncurry_apply_pair]
  unfold permute_optimized_untraced_loop0.body
  rw [range_none3 it ge]
  simp only [bind_ok,uncurry_apply_pair]

theorem internal_finished3 (it : core.ops.range.Range Usize) (state : State) (ge : it.end.val ≤ it.start.val) :
    permute_optimized_untraced_loop1 it state = .ok state := by
  unfold permute_optimized_untraced_loop1
  apply loop_done3
  simp only [uncurry_apply_pair]
  unfold permute_optimized_untraced_loop1.body
  rw [range_none3 it ge]
  simp only [bind_ok,uncurry_apply_pair]

theorem final_finished3 (it : core.ops.range.Range Usize) (state : State) (ge : it.end.val ≤ it.start.val) :
    permute_optimized_untraced_loop2 it state = .ok state := by
  unfold permute_optimized_untraced_loop2
  apply loop_done3
  simp only [uncurry_apply_pair]
  unfold permute_optimized_untraced_loop2.body
  rw [range_none3 it ge]
  simp only [bind_ok,uncurry_apply_pair]

#print axioms initial_body_cell3
#print axioms final_body_cell3
#print axioms internal_body_cell3
#print axioms initial_continue3
#print axioms internal_continue3
#print axioms final_continue3
#print axioms initial_finished3
#print axioms internal_finished3
#print axioms final_finished3
end AspisRefine.PoolHash3
end
