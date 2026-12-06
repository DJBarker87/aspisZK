import CompilerRowFrameApply24
import CompilerRowColumnsAgree23
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open aspis_prover.state_only_hiding in
/-- The emitted masking entry point changes only mask-eligible cells and keeps every column length;
the input trace had 1024 rows in each of its 16 columns. -/
theorem apply_same24 (platform : I1.PlatformWord64)
    (trace noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation) (material : StateOnlyMaskMaterial)
    (applied : AppliedStateOnlyMasks)
    (h : apply_pool_v1_pair_forest_mask_material_v1 trace material = ok (core.result.Result.Ok applied, noised)) :
    Same24 trace noised ∧ ∀ i : Nat, i < 16 → (trace.c1[i]!).val.length = 1024 := by
  unfold apply_pool_v1_pair_forest_mask_material_v1 at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  cases r with
  | Err e =>
    simp [core.result.Result.map_err,
      apply_pool_v1_pair_forest_mask_material_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError,
      apply_pool_v1_pair_forest_mask_material_v1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairHidingLayoutErrorV1StateOnlyMaskBuildError.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame] at h
  | Ok cells =>
    have hel := inventory_elig24 platform cells hr
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
    obtain ⟨r2, hr2, h⟩ := I1.bind_returns _ _ _ h
    cases r2 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame] at h
    | Ok active =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok] at h
      refine layout_same24 platform trace noised material _ active applied ?_ h
      intro c hc
      apply hel
      have e : (alloc.vec.Vec.deref cells).val = cells.val := by
        simp [alloc.vec.Vec.deref, Slice.from_val]
      rw [e] at hc
      exact hc

theorem vec_clone_ok24 (v : alloc.vec.Vec aspis_core.field.M31) :
    alloc.vec.CloneVec.clone aspis_core.field.M31.Insts.CoreCloneClone v = ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨out, hout, hv⟩ := I2.spec_return7 _ _
    (Slice.clone_spec (clone := aspis_core.field.M31.Insts.CoreCloneClone.clone) (s := v.slice)
      (by intro x _; rfl))
  rw [hout]
  subst hv
  simp

theorem clone_trace24 (t t' : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (h : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone t = ok t') :
    t'.c1 = t.c1 := by
  unfold aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  cases Result.ok_injective h
  obtain ⟨out, hout, hv⟩ := I2.spec_return7 _ _
    (core.array.CloneArray.clone_spec (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone) t.c1
      (fun x _ => vec_clone_ok24 x))
  have e : out = a := Result.ok_injective (hout.symm.trans ha)
  subst e
  exact hv.symm

end I2

namespace I3
open Aeneas Aeneas.Std Result ProverAspis

open aspis_prover.state_only_hiding in
/-- `MaskFrame23` from the emitted masking: the clone of the compiler's semantic c1 followed by
`apply_pool_v1_pair_forest_mask_material_v1`.  The used value cells are outside the mask-eligible set. -/
theorem mask_frame24 (platform : I1.PlatformWord64) (c : I1.Compilation)
    (noised_c1 noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (material : StateOnlyMaskMaterial) (applied : AppliedStateOnlyMasks)
    (hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone c.semantic_c1 = ok noised_c1)
    (hap : apply_pool_v1_pair_forest_mask_material_v1 noised_c1 material = ok (core.result.Result.Ok applied, noised)) :
    MaskFrame23 noised c := by
  obtain ⟨hsame, hrows⟩ := I2.apply_same24 platform noised_c1 noised material applied hap
  have hc1 := I2.clone_trace24 _ _ hcl
  refine ⟨fun i hi => (hsame.1 i).trans (hrows i hi), ?_⟩
  intro i r hu
  have hn : ¬ I2.Elig24 i r := by
    rintro ⟨ru, cu, hru, hcu, hfree⟩
    exact I2.free_not_used24 platform ru cu (by rw [hru, hcu]; exact hu) hfree
  rw [hsame.2 i r hn, hc1]

#print axioms mask_frame24
end I3
