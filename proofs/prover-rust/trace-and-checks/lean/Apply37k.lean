import Apply37j
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open Aeneas.Std.WP
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The give-back law of the ADOPTED `core::mem::take` row (owner, 16 November 2026 batch; contract `take(x) = (old value of
x, T::default())`, generic in `T`), at `T = Vec<M31>`, in the implication form already used for `Vec<QM31>`. -/
def StdMemTakeVecM31ReturnsOld : Prop :=
  ∀ (v v' s : alloc.vec.Vec aspis_core.field.M31),
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31) v = ok (v', s) → v' = v

/-- The same adopted row at `T = [Vec<M31>; 10]`. -/
def StdMemTakeArrVecM31ReturnsOld : Prop :=
  ∀ (a a' s : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize),
    core.mem.take (core.default.DefaultArray 10#usize (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) a
      = ok (a', s) → a' = a

/-- `apply_mask_material_for_layout` returning `Ok`: the masked trace is canonical with every column balanced over the rows
inactive in `active`, and the applied material hands the material's mask-only columns, `g` and `h1_padding` on unchanged. -/
theorem apply_layout_37 (platform : I1.PlatformWord64) (t1 : StdMemTakeVecM31ReturnsOld)
    (t2 : StdMemTakeArrVecM31ReturnsOld) (t3 : StdMemTakeVecQM31ReturnsOld)
    (trace noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (material : StateOnlyMaskMaterial)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (applied : AppliedStateOnlyMasks) (hinv : Inv37 trace) (hmat : ∀ x ∈ material.c1.val, CanonM31 x)
    (h : apply_mask_material_for_layout trace material cells active = ok (core.result.Result.Ok applied, noised)) :
    Inv37 noised ∧ (∀ c, c < 16 → BalM37 active (noised.c1[c]!).val) ∧
    applied.mask_only_c1 = material.mask_only_c1 ∧ applied.g = material.g ∧ applied.h1_padding = material.h1_padding := by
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
        have hvv : v = material.c1 := t1 _ _ _ hv
        have hi1 : Inv37 trace1 := add_cell_masks_inv37 cells v (by rw [hvv]; exact hmat) trace trace1 hinv ht1
        have hbal := balance_cols_37 platform deps active trace1 trace2 r hi1 ht2
        cases cf with
        | Continue u =>
          obtain ⟨⟨a, _⟩, ha, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨⟨v1, _⟩, hv1, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨⟨v2, _⟩, hv2, h⟩ := I1.bind_returns _ _ _ h
          have e := Result.ok_injective h
          have e0 := Prod.mk.inj e
          have e1 := core.result.Result.Ok.inj e0.1
          have e2 := e0.2
          subst e1
          subst e2
          have hr : r = core.result.Result.Ok () := by
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at hcf
            cases r with
            | Ok u' => cases u'; rfl
            | Err er => simp at hcf
          have hb2' := hbal hr
          refine ⟨?_, hb2', ?_, ?_, ?_⟩
          · intro j hj; exact ⟨(hb2' j hj).1, (hb2' j hj).2.1⟩
          · exact t2 _ _ _ ha
          · exact t3 _ _ _ hv1
          · exact t3 _ _ _ hv2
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
      · simp only [ite_true] at h
        simp at h
    · simp only [ite_true] at h
      simp at h
  · simp only [ite_true] at h
    simp at h

end I3
