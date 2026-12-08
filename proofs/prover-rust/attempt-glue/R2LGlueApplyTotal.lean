import R2LGlueApplyHelpers
import CompilerRowPoseidonColumnsAgree25

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace PTOP.R2L.Glue
open Aeneas Aeneas.Std Result ProverAspis PVQM31
open aspis_prover.state_only_hiding
open aspis_statement.pool_v1.pair_forest_hiding

local instance : Inhabited aspis_statement.trace_v4.TraceCell :=
  ⟨{ row := 0#u16, column := 0#u8 }⟩

/-!
# Totality of `apply_pool_v1_pair_forest_mask_material_v1` (Discharging Exit #1 `applyFailed`,
  Diamond-Free without `Site37n` / `Link37d`)
-/

/-- Adopted `core::mem::take` row (16 Nov 2026 batch: `take(x) = (old x, T::default())`),
totality + give-back at `T = Vec<M31>`. -/
def StdMemTakeVecM31Total : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.M31,
    ∃ s, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31) v = ok (v, s)

/-- Adopted `core::mem::take` row at `T = [Vec<M31>; 10]`. -/
def StdMemTakeArrVecM31Total : Prop :=
  ∀ a : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize,
    ∃ s, core.mem.take (core.default.DefaultArray 10#usize
      (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) a = ok (a, s)

/-- Adopted `core::mem::take` row at `T = Vec<QM31>`. -/
def StdMemTakeVecQM31Total : Prop :=
  ∀ v : alloc.vec.Vec aspis_core.field.QM31,
    ∃ s, core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) v = ok (v, s)

/-- Pure shape & canonicality of a built `StateOnlyMaskMaterial` for the frozen `pin3` layout. -/
structure GlueMaterialShape
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (active : Array Bool 1024#usize)
    (material : StateOnlyMaskMaterial) : Prop where
  hcells : pool_v1_pair_forest_relation_free_mask_cells_v1 = ok (.Ok cellsV)
  hact : pool_v1_pair_forest_copy_active_rows = ok (.Ok active)
  hmatch : ∀ r < 1024, active.val[r]! =
    Nat.testBit (aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[r / 16]!).val (r % 16)
  hc1_len : material.c1.val.length = cellsV.val.length
  hc1_can : ∀ x ∈ material.c1.val, CanonM31 x
  hmo_len : ∀ i < 10, (material.mask_only_c1.val[i]!).val.length = 1024
  hg_len : material.g.val.length = 1024
  hh1_len : material.h1_padding.val.length = 1024

/-- Discharges Stage 1–4 exit #1 (`applyFailed`): for every compiled payment (`CompileReturn32`)
and any `material` satisfying `GlueMaterialShape cellsV active material`,
`apply_pool_v1_pair_forest_mask_material_v1` ALWAYS succeeds and yields:
- `GlueTraceInv noised` (`noised_c1_len` + `noised_c1_canon`),
- `I3.MaskFramePoseidon25 noised compiled` (`noised_c1_poseidon`),
- `∀ c < 16, prover.inactive_sum_m31 (Vec.deref (noised.c1[c]!)) COPY_ACTIVE_ROW_MASKS = ok M31.ZERO`,
- `applied.mask_only_c1 = material.mask_only_c1`, `applied.g = material.g`, `applied.h1_padding = material.h1_padding`. -/
theorem apply_pool_v1_mask_material_total (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (anyR : AspisContracts.CoreIteratorAny.rangeUsizeProver)
    (pairEq : AspisContracts.CoreOptionResultCombinators.pairUsizeEqProver)
    (mt1 : StdMemTakeVecM31Total)
    (mt2 : StdMemTakeArrVecM31Total)
    (mt3 : StdMemTakeVecQM31Total)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (returned : I3.CompileReturn32 payment compiled)
    (cellsV : alloc.vec.Vec aspis_statement.trace_v4.TraceCell)
    (active : Array Bool 1024#usize)
    (material : StateOnlyMaskMaterial) (hshape : GlueMaterialShape cellsV active material) :
    ∃ (applied : AppliedStateOnlyMasks)
      (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation),
      apply_pool_v1_pair_forest_mask_material_v1 compiled.semantic_c1 material =
        ok (.Ok applied, noised) ∧
      GlueTraceInv noised ∧
      I3.MaskFramePoseidon25 noised compiled ∧
      (∀ c < 16, prover.inactive_sum_m31 (alloc.vec.Vec.deref (noised.c1[c]!))
        aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS = ok aspis_core.field.M31.ZERO) ∧
      applied.mask_only_c1 = material.mask_only_c1 ∧
      applied.g = material.g ∧
      applied.h1_padding = material.h1_padding := by
  have hcells := hshape.hcells
  have hact := hshape.hact
  have hmatch := hshape.hmatch
  have hinv0 : GlueTraceInv compiled.semantic_c1 := glue_trace_inv_of_compile32 platform payment compiled returned
  have ⟨hcells_bd, hcells_r13⟩ :=
    forest_mask_cells_bounds_and_row13 platform contents reserve72 anyR pairEq cellsV hcells
  have hact13 : active.val[13]! = false := by
    rw [hmatch 13 (by omega)]; exact row13_not_active_mask
  obtain ⟨i1024, hi1024, hi1024_val⟩ := I2.state_rows24 platform
  have hb_false : any_m31_column_len_differs (Array.to_slice compiled.semantic_c1.c1) i1024 = ok false := by
    apply any_m31_column_len_differs_false platform
    intro j hj
    have hj16 : j < 16 := by simpa [Array.to_slice, Slice.from_val, compiled.semantic_c1.c1.property] using hj
    have he := (hinv0 j hj16).1
    simpa [Array.to_slice, Slice.from_val, Array.getElem!_Nat_eq, hi1024_val] using he
  have hb1_false : any_m31_column_len_differs (Array.to_slice material.mask_only_c1) i1024 = ok false := by
    apply any_m31_column_len_differs_false platform
    intro j hj
    have hj10 : j < 10 := by simpa [Array.to_slice, Slice.from_val, material.mask_only_c1.property] using hj
    have he := hshape.hmo_len j hj10
    simpa [Array.to_slice, Slice.from_val, hi1024_val] using he
  have hne_c1 : (alloc.vec.Vec.len material.c1 != Slice.len (alloc.vec.Vec.deref cellsV)) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq
    simpa [alloc.vec.Vec.len_val, Slice.len_val, alloc.vec.Vec.deref, Slice.from_val] using hshape.hc1_len
  have hne_g : (alloc.vec.Vec.len material.g != i1024) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val, hi1024_val]; exact hshape.hg_len
  have hne_h1 : (alloc.vec.Vec.len material.h1_padding != i1024) = false := by
    rw [bne_eq_false_iff_eq]; apply UScalar.eq_of_val_eq
    rw [alloc.vec.Vec.len_val, hi1024_val]; exact hshape.hh1_len
  have hbd_slice : ∀ c ∈ (alloc.vec.Vec.deref cellsV).val, c.column.val < 16 ∧ c.row.val < 1024 := by
    simpa [alloc.vec.Vec.deref, Slice.from_val] using hcells_bd
  obtain ⟨deps, hdeps_loop, hdeps_inv, _, hdeps_seen⟩ :=
    inactive_dependent_rows_loop_ok platform (alloc.vec.Vec.deref cellsV) active hbd_slice
      (alloc.vec.Vec.deref cellsV).val.length 0#usize (Array.repeat 16#usize none) (by simp)
      (by
        intro col _ d hd
        have : (Array.repeat 16#usize (none : Option Usize))[col]! = none := by
          rw [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
          split <;> rfl
        rw [this] at hd; cases hd)
  have hdeps_ok : inactive_dependent_rows (alloc.vec.Vec.deref cellsV) active = ok deps := by
    unfold inactive_dependent_rows; simp only [bind_ok]; exact hdeps_loop
  have hdeps_some : ∀ col < 16, deps[col]!.isSome = true := by
    intro col hcol
    obtain ⟨tc, htc_mem, htc_col, htc_row⟩ := hcells_r13 col hcol
    have htc_mem' : tc ∈ (alloc.vec.Vec.deref cellsV).val := by
      simpa [alloc.vec.Vec.deref, Slice.from_val] using htc_mem
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem htc_mem'
    have hgetk : (alloc.vec.Vec.deref cellsV).val[k]! = tc := by
      rw [getElem!_pos _ k hk]; exact hkeq
    have hs := hdeps_seen k (by simp) hk (by rw [hgetk, htc_row]; exact hact13)
    rw [hgetk, htc_col] at hs; exact hs
  have hb2_false : any_dependent_is_none deps = ok false := by
    unfold any_dependent_is_none
    exact any_dependent_is_none_loop_false platform deps hdeps_some 16 0#usize (by simp)
  have hdeps_ex : ∀ col < 16, ∃ d, deps[col]! = some d ∧ d.val < 1024 ∧ active.val[d.val]! = false := by
    intro col hcol
    have hs := hdeps_some col hcol
    cases ho : deps[col]! with
    | none => rw [ho] at hs; cases hs
    | some d => exact ⟨d, rfl, hdeps_inv col hcol d ho⟩
  obtain ⟨_, htake_c1⟩ := mt1 material.c1
  obtain ⟨trace1, hadd_loop, hinv1⟩ :=
    add_cell_masks_loop_total platform (alloc.vec.Vec.deref cellsV) material.c1
      hbd_slice (by simpa [alloc.vec.Vec.deref, Slice.from_val] using hshape.hc1_len) hshape.hc1_can
      (alloc.vec.Vec.deref cellsV).val.length 0#usize
      compiled.semantic_c1 (by simp) hinv0
  have hadd_ok : add_cell_masks compiled.semantic_c1 (alloc.vec.Vec.deref cellsV) material.c1 = ok trace1 :=
    hadd_loop
  obtain ⟨trace2, hbal_ok, hinv2, hbal2⟩ :=
    balance_trace_columns_loop_total platform deps active
      aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS hmatch hdeps_ex
      16 0#usize trace1 (by simp) hinv1 (by intro c hc; simp at hc)
  obtain ⟨_, htake_mo⟩ := mt2 material.mask_only_c1
  obtain ⟨_, htake_g⟩ := mt3 material.g
  obtain ⟨_, htake_h1⟩ := mt3 material.h1_padding
  let applied : AppliedStateOnlyMasks :=
    { mask_only_c1 := material.mask_only_c1
      g := material.g
      h1_padding := material.h1_padding
      mask_nonce := material.mask_nonce }
  have hlay_eq : apply_mask_material_for_layout compiled.semantic_c1 material
      (alloc.vec.Vec.deref cellsV) active = ok (.Ok applied, trace2) := by
    unfold apply_mask_material_for_layout
    simp only [lift, bind_ok, hi1024, hb_false, Bool.false_eq_true, ↓reduceIte,
      hne_c1, hb1_false, hne_g, hne_h1, hdeps_ok, hb2_false, htake_c1]
    change (do
      let trace1' ← add_cell_masks compiled.semantic_c1 (alloc.vec.Vec.deref cellsV) material.c1
      let (r, t2) ← balance_trace_columns trace1' deps active
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | .Continue _ =>
        let (a, _) ← core.mem.take (core.default.DefaultArray 10#usize
          (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) material.mask_only_c1
        let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
        let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
        ok (core.result.Result.Ok
          ({ mask_only_c1 := a, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
            AppliedStateOnlyMasks), t2)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AppliedStateOnlyMasks (core.convert.FromSame StateOnlyMaskBuildError) residual
        ok (r1, t2)) = ok (.Ok applied, trace2)
    rw [hadd_ok, bind_ok]
    have hbal_eq : balance_trace_columns trace1 deps active = ok (.Ok (), trace2) := hbal_ok
    rw [hbal_eq, bind_ok]
    change (do
      let cf ← core.result.Result.Insts.CoreOpsTry.branch
        (core.result.Result.Ok () : core.result.Result Unit StateOnlyMaskBuildError)
      match cf with
      | .Continue _ =>
        let (a, _) ← core.mem.take (core.default.DefaultArray 10#usize
          (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.M31)) material.mask_only_c1
        let (v1, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.g
        let (v2, _) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault aspis_core.field.QM31) material.h1_padding
        ok (core.result.Result.Ok
          ({ mask_only_c1 := a, g := v1, h1_padding := v2, mask_nonce := material.mask_nonce } :
            AppliedStateOnlyMasks), trace2)
      | .Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          AppliedStateOnlyMasks (core.convert.FromSame StateOnlyMaskBuildError) residual
        ok (r1, trace2)) = ok (.Ok applied, trace2)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, htake_mo, htake_g, htake_h1]
    rfl
  have happ : apply_pool_v1_pair_forest_mask_material_v1 compiled.semantic_c1 material =
      ok (.Ok applied, trace2) := by
    unfold apply_pool_v1_pair_forest_mask_material_v1
    rw [hcells]
    simp only [bind_ok, core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch, hact]
    exact hlay_eq
  have hcl : aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
      compiled.semantic_c1 = ok compiled.semantic_c1 := by
    unfold aspis_statement.state_only_trace.StateOnlyTraceFoundation.Insts.CoreCloneClone.clone
    have hvec : ∀ v ∈ compiled.semantic_c1.c1.val,
        (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone).clone v = ok v := by
      intro v _; exact I2.vec_clone_ok24 v
    obtain ⟨out, hout, hv⟩ := I2.spec_return7 _ _
      (core.array.CloneArray.clone_spec
        (core.clone.CloneallocvecVec aspis_core.field.M31.Insts.CoreCloneClone)
        compiled.semantic_c1.c1 hvec)
    rw [hout]; subst hv; simp only [bind_ok]
  have hpos := I3.mask_frame_poseidon25 platform compiled compiled.semantic_c1 trace2 material applied hcl happ
  exact ⟨applied, trace2, happ, hinv2, hpos, hbal2, rfl, rfl, rfl⟩

#print axioms apply_pool_v1_mask_material_total

end PTOP.R2L.Glue
