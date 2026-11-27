import CompilerRowFrameAdd24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open aspis_prover.state_only_hiding in
theorem add_masks_body24 (cells : Slice aspis_statement.trace_v4.TraceCell) (masks : alloc.vec.Vec aspis_core.field.M31)
    (hcells : ∀ c ∈ cells.val, Elig24 c.column.val c.row.val)
    (t0 trace : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (index : Usize)
    (hsame : Same24 t0 trace) :
    I1.Returns (fun r => match r with
      | .cont p => Same24 t0 p.1
      | .done t => Same24 t0 t) (add_cell_masks_loop.body cells masks trace index) := by
  intro r hr
  unfold add_cell_masks_loop.body at hr
  by_cases hlt : index < Slice.len cells
  · simp only [hlt, ↓reduceIte] at hr
    obtain ⟨tc, htc, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨m, hm, hr⟩ := I1.bind_returns _ _ _ hr
    obtain ⟨t1, ht1, hr⟩ := I1.bind_returns _ _ _ hr
    have hel := I1.slice_index_preserves (fun c => Elig24 c.column.val c.row.val) cells index tc hcells htc
    have hs1 := add_cell_mask_same24 trace tc m t1 hel ht1
    simp only [lift, bind_ok] at hr
    cases Result.ok_injective hr
    exact same24_trans hsame hs1
  · simp only [hlt, ↓reduceIte] at hr
    cases Result.ok_injective hr
    exact hsame

open aspis_prover.state_only_hiding in
theorem add_masks24 (cells : Slice aspis_statement.trace_v4.TraceCell) (masks : alloc.vec.Vec aspis_core.field.M31)
    (hcells : ∀ c ∈ cells.val, Elig24 c.column.val c.row.val)
    (trace out : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (h : add_cell_masks trace cells masks = ok out) : Same24 trace out := by
  unfold add_cell_masks add_cell_masks_loop at h
  exact I1.loop_return_invariant (fun s => add_cell_masks_loop.body cells masks s.1 s.2)
    (fun s => Same24 trace s.1) (fun t => Same24 trace t)
    (by
      rintro ⟨t, i⟩ hs r hr
      have key := add_masks_body24 cells masks hcells trace t i hs r hr
      cases r <;> exact key)
    (trace, 0#usize) (same24_refl trace) out h

#print axioms add_masks24
end I2
