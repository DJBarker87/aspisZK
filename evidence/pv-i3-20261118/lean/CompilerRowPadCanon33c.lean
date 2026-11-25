import CompilerRowPadCanon33b
noncomputable section
open scoped BigOperators
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- DRAFT std row (23 November 2026, NOT adopted; to be put to the owner): `core::mem::take` on a `Vec<QM31>` returns the
previous value of its argument (the give-back law of `mem::take`; the emitted second component is the replacement
`Default::default()` and is not constrained).  Stated as an implication, so it claims no totality. -/
def StdMemTakeVecQM31ReturnsOld : Prop :=
  ∀ (v v' s : alloc.vec.Vec aspis_core.field.QM31),
    core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) v = ok (v', s) → v' = v

/-- A successful `apply_mask_material_for_layout` hands the material's padding vector on unchanged (it is `mem::take`n). -/
theorem layout_h1_33 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld)
    (trace noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (material : StateOnlyMaskMaterial)
    (cells : Slice aspis_statement.trace_v4.TraceCell) (active : Array Bool 1024#usize)
    (applied : AppliedStateOnlyMasks)
    (h : apply_mask_material_for_layout trace material cells active = ok (core.result.Result.Ok applied, noised)) :
    applied.h1_padding = material.h1_padding := by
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
        cases cf with
        | Continue u =>
          obtain ⟨⟨a, _⟩, ha, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨⟨v1, _⟩, hv1, h⟩ := I1.bind_returns _ _ _ h
          obtain ⟨⟨v2, _⟩, hv2, h⟩ := I1.bind_returns _ _ _ h
          have e := Result.ok_injective h
          have e1 := core.result.Result.Ok.inj (Prod.mk.inj e).1
          subst e1
          have e2 : v2 = material.h1_padding := by
            exact takeRow _ _ _ hv2
          exact e2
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

/-- `apply_pool_v1_pair_forest_mask_material_v1` returning `Ok applied`: the applied padding is the material's. -/
theorem apply_h1_33 (platform : I1.PlatformWord64) (takeRow : StdMemTakeVecQM31ReturnsOld)
    (trace noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (material : StateOnlyMaskMaterial)
    (applied : AppliedStateOnlyMasks)
    (h : apply_pool_v1_pair_forest_mask_material_v1 trace material = ok (core.result.Result.Ok applied, noised)) :
    applied.h1_padding = material.h1_padding := by
  unfold apply_pool_v1_pair_forest_mask_material_v1 at h
  bn r hr
  bt r1 hr1 val
  bt r2 hr2 val1
  exact layout_h1_33 platform takeRow _ _ _ _ _ _ h

#print axioms layout_h1_33
#print axioms apply_h1_33
end I3
