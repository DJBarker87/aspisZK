import CompilerRowFrameLen24
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open aspis_prover.state_only_hiding in
theorem balance_loop24 (deps : Array (Option Usize) 16#usize) (active : Array Bool 1024#usize) (hd : Dep24 deps)
    (trace t' : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (column : Usize)
    (r : core.result.Result Unit StateOnlyMaskBuildError)
    (h : balance_trace_columns_loop trace deps active column = ok (r, t')) : Same24 trace t' := by
  unfold balance_trace_columns_loop at h
  exact I1.loop_return_invariant (fun s => balance_trace_columns_loop.body deps active s.1 s.2)
    (fun s => Same24 trace s.1) (fun p => Same24 trace p.2)
    (by
      rintro ⟨t, i⟩ hs q hq
      have key := balance_body24 deps active hd trace t i hs q hq
      cases q <;> exact key)
    (trace, column) (same24_refl trace) (r, t') h

open aspis_prover.state_only_hiding in
/-- On a successful return of `apply_mask_material_for_layout` the frame holds, and every column of
the input trace had the full row count. -/
theorem layout_same24 (platform : I1.PlatformWord64)
    (trace noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (material : StateOnlyMaskMaterial)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (applied : AppliedStateOnlyMasks)
    (hcells : ∀ c ∈ cells.val, Elig24 c.column.val c.row.val)
    (h : apply_mask_material_for_layout trace material cells active = ok (core.result.Result.Ok applied, noised)) :
    Same24 trace noised ∧ ∀ i : Nat, i < 16 → (trace.c1[i]!).val.length = 1024 := by
  unfold apply_mask_material_for_layout at h
  simp only [lift, bind_ok] at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  cases b
  · simp only [Bool.false_eq_true, ite_false] at h
    by_cases h1 : alloc.vec.Vec.len material.c1 != Slice.len cells
    · simp only [h1, ite_true] at h
      simp at h
    simp only [h1, ite_false, Bool.false_eq_true] at h
    obtain ⟨b1, hb1, h⟩ := I1.bind_returns _ _ _ h
    cases b1
    · simp only [Bool.false_eq_true, ite_false] at h
      by_cases h3 : alloc.vec.Vec.len material.g != i
      · simp only [h3, ite_true] at h
        simp at h
      simp only [h3, ite_false, Bool.false_eq_true] at h
      by_cases h4 : alloc.vec.Vec.len material.h1_padding != i
      · simp only [h4, ite_true] at h
        simp at h
      simp only [h4, ite_false, Bool.false_eq_true] at h
      obtain ⟨deps, hdeps, h⟩ := I1.bind_returns _ _ _ h
      obtain ⟨b2, hb2, h⟩ := I1.bind_returns _ _ _ h
      cases b2
      · simp only [Bool.false_eq_true, ite_false] at h
        obtain ⟨⟨v, vv⟩, hv, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨trace1, ht1, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨⟨r, trace2⟩, ht2, h⟩ := I1.bind_returns _ _ _ h
        obtain ⟨cf, hcf, h⟩ := I1.bind_returns _ _ _ h
        have hd := dep_rows24 cells active hcells deps hdeps
        have s1 := add_masks24 cells v hcells trace trace1 ht1
        have s2 := balance_loop24 deps active hd trace1 trace2 0#usize r ht2
        have hnoised : trace2 = noised := by
          cases cf with
          | Continue u =>
            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
            obtain ⟨_, _, h⟩ := I1.bind_returns _ _ _ h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            exact e.2
          | Break res =>
            obtain ⟨r1, hr1, h⟩ := I1.bind_returns _ _ _ h
            have e := Result.ok_injective h
            simp only [Prod.mk.injEq] at e
            have e1 := e.1
            cases res with
            | Ok x => exact nomatch x
            | Err er =>
              simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame] at hr1
              subst hr1
              simp at e1
        subst hnoised
        refine ⟨same24_trans s1 s2, ?_⟩
        have hrows := state_rows24 platform
        obtain ⟨z, hz, vz⟩ := hrows
        rw [hz] at hi
        have hzz := Result.ok_injective hi
        subst hzz
        have hl := len_check24 platform _ _ hb
        intro j hj
        have hlen : trace.c1.val.length = 16 := by rw [Array.length_eq]; simp
        have e : (Array.to_slice trace.c1).val = trace.c1.val := by simp [Array.to_slice, Slice.from_val]
        have hh := hl j (by rw [e, hlen]; exact hj)
        rw [e] at hh
        rw [Array.getElem!_Nat_eq]
        rw [hh]
        omega
      · simp only [ite_true] at h
        simp at h
    · simp only [ite_true] at h
      simp at h
  · simp only [ite_true] at h
    simp at h

#print axioms layout_same24
end I2
