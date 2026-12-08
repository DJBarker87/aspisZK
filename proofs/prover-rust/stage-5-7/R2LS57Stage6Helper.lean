import PlatformWord
import R2LS57Stage6Reg
import CompilerRowCopyRegistry25
import CompilerRowCopyVals25
import ClientQM31InverseRefine

/-!
# Stage 6 Helper Closure & `no_pole` Totality (`R2LS57Stage6Helper`)

Proves deterministic totality and exact `s57HelperExact` branch alignment for:
- `host_semantic.no_pole` (`host_semantic_no_pole_total`)
- `pool_v1_pair_forest_copy_rows_v1` (`pool_v1_pair_forest_copy_rows_v1_total`)
- `aspis_statement.logup.build_copy_logup_helper` (`build_copy_logup_helper_total`)
- `host_semantic.build_with_material.closure_1.call_once` (`closure_1_call_once_total`)
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
open aspis_core.state_only_hiding aspis_prover.state_only_hiding aspis_prover.state_only_entropy
open aspis_statement.pool_v1.pair_trace aspis_statement.pool_v1.pair_forest_trace
open aspis_statement.pool_v1.pair_tree_hiding aspis_statement.pool_v1.pair_forest_hiding
open PVSim PVSim.Prelude PVSim.PreludeJoin
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Model

/-! ## 5. `host_semantic.no_pole` Totality -/

private theorem bank_cell_total_any
    (columns : Array (alloc.vec.Vec aspis_core.field.M31) 16#usize)
    (column row : Usize) (_platform : I1.PlatformWord64) :
    ∃ o, host_semantic.bank_cell columns column row = ok o := by
  unfold host_semantic.bank_cell
  by_cases hc : column >= 16#usize
  · simp only [hc, ↓reduceIte]; exact ⟨none, rfl⟩
  · have hc_lt : column.val < columns.val.length := by
      have h16 : (16#usize).val = 16 := rfl
      have hlen : columns.val.length = 16 := by simpa [h16] using columns.property
      have hnot : ¬ (16#usize).val ≤ column.val := hc
      omega
    simp only [hc, ↓reduceIte]
    obtain ⟨v, hv, _⟩ := arr_idx_ok columns column hc_lt
    rw [hv]
    simp only [bind_tc_eq, bind_ok]
    by_cases hr : row >= alloc.vec.Vec.len v
    · simp only [hr, ↓reduceIte]; exact ⟨none, rfl⟩
    · have hr_lt : row.val < v.val.length := by
        have hnot : ¬ (alloc.vec.Vec.len v).val ≤ row.val := hr
        have hl : (alloc.vec.Vec.len v).val = v.val.length := rfl
        omega
      simp only [hr, ↓reduceIte]
      obtain ⟨m, hm, _⟩ := slice_idx_ok v.slice row hr_lt
      have hvm : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31)
          v row = ok m := by
        simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
          core.slice.index.Usize.index, alloc.vec.Vec.deref] using hm
      rw [hvm]
      exact ⟨some m, by simp only [bind_tc_eq, bind_ok]⟩

private theorem limb_value_total_any (platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1) (limb : PoolV1PairTupleLimbV1) :
    ∃ r, host_semantic.limb_value trace limb = ok r ∧
      (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
  unfold host_semantic.limb_value
  cases limb with
  | Zero => exact ⟨.Ok aspis_core.field.M31.ZERO, rfl, fun _ h => nomatch h⟩
  | Cell source offset =>
    unfold host_semantic.trace_cell
    simp only [lift, bind_tc_eq, bind_ok]
    cases source.bank with
    | Stable =>
      obtain ⟨o, ho⟩ := bank_cell_total_any trace.stable.c1 _ _ platform
      rw [ho]; simp only [bind_tc_eq, bind_ok]
      cases o with
      | none => exact ⟨.Err r1_wire.Error.Public, rfl, fun _ h => by cases h; rfl⟩
      | some v =>
        obtain ⟨m, hm⟩ := m31_add_total_any v offset
        exact ⟨.Ok m, by simp only [hm, bind_tc_eq, bind_ok], fun _ h => nomatch h⟩
    | Late =>
      obtain ⟨o, ho⟩ := bank_cell_total_any trace.late _ _ platform
      rw [ho]; simp only [bind_tc_eq, bind_ok]
      cases o with
      | none => exact ⟨.Err r1_wire.Error.Public, rfl, fun _ h => by cases h; rfl⟩
      | some v =>
        obtain ⟨m, hm⟩ := m31_add_total_any v offset
        exact ⟨.Ok m, by simp only [hm, bind_tc_eq, bind_ok], fun _ h => nomatch h⟩

private theorem tuple_limbs_total_any (platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1) (tuple : PoolV1PairCopyTupleV1) :
    ∃ r, host_semantic.tuple_limbs trace tuple = ok r ∧
      (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
  have h16 : (16#usize).val = 16 := rfl
  have hlen : tuple.limbs.val.length = 16 := by simpa [h16] using tuple.limbs.property
  have step : ∀ (i : Usize) (hi : i.val < 16)
      (k : aspis_core.field.M31 → Result (core.result.Result (Array aspis_core.field.M31 16#usize) r1_wire.Error)),
      (∀ m, ∃ r, k m = ok r ∧ (∀ e, r = .Err e → e = r1_wire.Error.Public)) →
      ∃ r,
        (do
          let l ← Array.index_usize tuple.limbs i
          let r0 ← host_semantic.limb_value trace l
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r0
          match cf with
          | .Continue v => k v
          | .Break res =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (Array aspis_core.field.M31 16#usize) (core.convert.FromSame r1_wire.Error) res) = ok r ∧
        (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
    intro i hi k hk
    obtain ⟨l, hl, _⟩ := arr_idx_ok tuple.limbs i (by omega)
    obtain ⟨r0, hr0, herr0⟩ := limb_value_total_any platform trace l
    cases r0 with
    | Ok v =>
      obtain ⟨r, hr, herr⟩ := hk v
      refine ⟨r, ?_, herr⟩
      simp only [hl, hr0, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
      exact hr
    | Err e =>
      refine ⟨.Err e, ?_, fun e' h => by cases h; exact herr0 e rfl⟩
      simp only [hl, hr0, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
  unfold host_semantic.tuple_limbs
  apply step 0#usize (by decide); intro _
  apply step 1#usize (by decide); intro _
  apply step 2#usize (by decide); intro _
  apply step 3#usize (by decide); intro _
  apply step 4#usize (by decide); intro _
  apply step 5#usize (by decide); intro _
  apply step 6#usize (by decide); intro _
  apply step 7#usize (by decide); intro _
  apply step 8#usize (by decide); intro _
  apply step 9#usize (by decide); intro _
  apply step 10#usize (by decide); intro _
  apply step 11#usize (by decide); intro _
  apply step 12#usize (by decide); intro _
  apply step 13#usize (by decide); intro _
  apply step 14#usize (by decide); intro _
  apply step 15#usize (by decide); intro _
  exact ⟨_, rfl, fun _ h => nomatch h⟩

private theorem add_copy_endpoint_total_any (platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1)
    (values : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
    (arity : alloc.vec.Vec (Array Usize 2#usize))
    (hvals : values.val.length = 1024) (harity : arity.val.length = 1024)
    (side : Usize) (hside : side.val < 2)
    (tuple : PoolV1PairCopyTupleV1) (tag : aspis_core.field.M31)
    (lambda : aspis_core.field.QM31) :
    ∃ r values1 arity1,
      host_semantic.add_copy_endpoint trace values arity side tuple tag lambda =
        ok (r, values1, arity1) ∧
      values1.val.length = 1024 ∧ arity1.val.length = 1024 ∧
      (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
  have h2 : (2#usize).val = 2 := rfl
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold host_semantic.add_copy_endpoint
  simp only [lift, bind_tc_eq, bind_ok]
  let row := core.convert.num.FromUsizeU16.from tuple.row
  by_cases hge : row >= 1024#usize
  · simp only [row] at hge
    simp only [hge, ↓reduceIte]
    exact ⟨.Err r1_wire.Error.Public, values, arity, rfl, hvals, harity, fun _ h => by cases h; rfl⟩
  · have hrow_lt : row.val < 1024 := by
      have : ¬ (1024#usize).val ≤ row.val := hge; omega
    simp only [row] at hge
    simp only [hge, ↓reduceIte]
    have hrow_a : row.val < arity.slice.val.length := by change row.val < arity.val.length; omega
    obtain ⟨a, ha, _⟩ := slice_idx_ok arity.slice row hrow_a
    have hva : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Usize 2#usize))
        arity row = ok a := by
      simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
        core.slice.index.Usize.index, alloc.vec.Vec.deref] using ha
    have ha_len : a.val.length = 2 := by simpa [h2] using a.property
    obtain ⟨slot, hslot, _⟩ := arr_idx_ok a side (by omega)
    rw [hva]; simp only [bind_tc_eq, bind_ok]
    rw [hslot]; simp only [bind_tc_eq, bind_ok]
    by_cases hsge : slot >= 2#usize
    · simp only [hsge, ↓reduceIte]
      exact ⟨.Err r1_wire.Error.Public, values, arity, rfl, hvals, harity, fun _ h => by cases h; rfl⟩
    · have hslot_lt : slot.val < 2 := by
        have : ¬ (2#usize).val ≤ slot.val := hsge; omega
      simp only [hsge, ↓reduceIte, hslot, bind_tc_eq, bind_ok]
      obtain ⟨⟨a1, back_a⟩, hp_a1, _, hp_a1_back⟩ := slice_idx_mut_ok arity.slice row hrow_a
      have hv_am : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array Usize 2#usize))
          arity row = ok (a1, fun x => ⟨back_a x⟩) := by
        simp only [alloc.vec.Vec.index_mut, core.slice.index.SliceIndexUsizeSlice,
          core.slice.index.Usize.index_mut, alloc.vec.Vec.deref_mut, hp_a1, bind_tc_eq, bind_ok]; rfl
      have ha1_len : a1.val.length = 2 := by simpa [h2] using a1.property
      obtain ⟨i1, hi1, _⟩ := arr_idx_ok a1 side (by omega)
      obtain ⟨⟨i_mut, back_i⟩, hp_i1, _, _⟩ := arr_idx_mut_ok a1 side (by omega)
      obtain ⟨r_tl, hr_tl, herr_tl⟩ := tuple_limbs_total_any platform trace tuple
      rw [hv_am]
      simp [hi1, hp_i1, hr_tl, lift, bind_tc_eq, bind_ok]
      cases r_tl with
      | Err e =>
        refine ⟨.Err e, values, ⟨back_a (back_i (Std.Usize.wrapping_add i1 1#usize))⟩,
          ?_, hvals, ?_, fun e' h => by cases h; exact herr_tl e rfl⟩
        · simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
        · change (back_a (back_i (Std.Usize.wrapping_add i1 1#usize))).val.length = 1024
          rw [hp_a1_back, List.length_set]; exact harity
      | Ok val =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
        have hrow_v : row.val < values.slice.val.length := by change row.val < values.val.length; omega
        obtain ⟨a2, ha2, _⟩ := slice_idx_ok values.slice row hrow_v
        have ha2_len : a2.val.length = 2 := by simpa [h2] using a2.property
        obtain ⟨a3, ha3, _⟩ := arr_idx_ok a2 side (by omega)
        have ha3_len : a3.val.length = 2 := by simpa [h2] using a3.property
        obtain ⟨q, hq, _⟩ := arr_idx_ok a3 slot (by omega)
        obtain ⟨q1, hq1⟩ := compress_tagged_tuple_total_any tag (Array.to_slice val) lambda
        obtain ⟨q2, hq2⟩ := qm31_add_total_any q q1
        obtain ⟨⟨v5, back_v5⟩, hp_v5, _, _⟩ := arr_idx_mut_ok a2 side (by omega)
        have hv5_len : v5.val.length = 2 := by simpa [h2] using v5.property
        obtain ⟨a6, ha6, _⟩ := arr_upd_ok v5 slot q2 (by omega)
        have hva2' : values.index_usize row = ok a2 := ha2
        have hv_vm' : values.index_mut_usize row = ok (a2, values.set row) := by
          unfold alloc.vec.Vec.index_mut_usize; rw [hva2']; simp [bind_tc_eq, bind_ok]
        refine ⟨.Ok (), values.set row (back_v5 a6), ⟨back_a (back_i (Std.Usize.wrapping_add i1 1#usize))⟩,
          ?_, ?_, ?_, fun _ h => nomatch h⟩
        · rw [hva2']; simp only [ha3, hq, lift, hq1, hq2, bind_tc_eq, bind_ok]
          rw [hv_vm']; simp [hp_v5, ha6, bind_tc_eq, bind_ok]
        · simp [alloc.vec.Vec.set, hvals]
        · change (back_a (back_i (Std.Usize.wrapping_add i1 1#usize))).val.length = 1024
          rw [hp_a1_back, List.length_set]; exact harity

private theorem add_copy_link_total_any (platform : I1.PlatformWord64)
    (trace : PoolV1PairForestTraceV1)
    (values : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
    (arity : alloc.vec.Vec (Array Usize 2#usize))
    (hvals : values.val.length = 1024) (harity : arity.val.length = 1024)
    (link : PoolV1PairCopyLinkV1) (lambda : aspis_core.field.QM31) :
    ∃ r values1 arity1,
      host_semantic.add_copy_link trace values arity link lambda = ok (r, values1, arity1) ∧
      values1.val.length = 1024 ∧ arity1.val.length = 1024 ∧
      (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
  have h0 : (0#usize).val < 2 := by decide
  have h1 : (1#usize).val < 2 := by decide
  unfold host_semantic.add_copy_link
  obtain ⟨r1, v1, a1, ha_ep, hv1, ha1, he1⟩ := add_copy_endpoint_total_any platform trace values arity
    hvals harity 0#usize h0 link.producer link.tag lambda
  rw [ha_ep]
  simp only [bind_tc_eq, bind_ok]
  cases r1 with
  | Err e =>
    refine ⟨core.result.Result.Err e, v1, a1, ?_, hv1, ha1, fun e' h => by cases h; exact he1 e rfl⟩
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
  | Ok _ =>
    obtain ⟨r2, v2, a2, h2, hv2, ha2, he2⟩ := add_copy_endpoint_total_any platform trace v1 a1
      hv1 ha1 1#usize h1 link.consumer link.tag lambda
    exact ⟨r2, v2, a2, by simp [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok, h2],
      hv2, ha2, he2⟩

private theorem from_elem_total_s6 {T : Type} (inst : core.clone.Clone T)
    (hclone : ∀ x : T, inst.clone x = ok x) (x : T) (n : Usize) :
    ∃ v : alloc.vec.Vec T, alloc.vec.from_elem inst x n = ok v ∧ v.val.length = n.val := by
  obtain ⟨v, hv, hrep⟩ := I2.spec_to_ok29 (alloc.vec.from_elem_spec inst x n (hclone x))
  exact ⟨v, hv, by rw [hrep.1]; simp⟩

private theorem lean_copy_row_values_total_any (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents) (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (trace : PoolV1PairForestTraceV1) (lambda : aspis_core.field.QM31) :
    ∃ r, host_semantic.lean_copy_row_values trace lambda = ok r ∧
      (∀ v, r = .Ok v → v.val.length = 1024) ∧
      (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold host_semantic.lean_copy_row_values
  obtain ⟨rreg, hreg⟩ := build_pool_v1_pair_forest_copy_registry_v1_total platform contents reserve72
  rw [hreg]
  simp only [bind_tc_eq, bind_ok]
  cases rreg with
  | Err e =>
    refine ⟨core.result.Result.Err r1_wire.Error.Public, ?_, ?_, ?_⟩
    · simp only [core.result.Result.map_err,
        host_semantic.lean_copy_row_values.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error,
        host_semantic.lean_copy_row_values.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error.call_once,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
    · intro _ h; cases h
    · intro _ h; cases h; rfl
  | Ok reg =>
    have hreg_len : reg.val.length = 136 := I2.registry_success_length12 reg hreg
    simp only [core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_eq, bind_ok]
    have hcl_q : ∀ x : Array (Array aspis_core.field.QM31 2#usize) 2#usize,
        (core.clone.CloneArray 2#usize
          (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone)).clone x =
          ok x := by
      intro x
      have h1 : ∀ y : Array aspis_core.field.QM31 2#usize,
          (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone).clone y =
            ok y := fun y => by
        obtain ⟨y', hy', heq⟩ := I2.spec_to_ok29
          (core.array.CloneArray.clone_spec aspis_core.field.QM31.Insts.CoreCloneClone y
            (fun _ _ => rfl))
        simpa [heq] using hy'
      obtain ⟨x', hx', heq⟩ := I2.spec_to_ok29
        (core.array.CloneArray.clone_spec
          (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone) x
          (fun y _ => h1 y))
      simpa [heq] using hx'
    have hcl_u : ∀ x : Array Usize 2#usize,
        (core.clone.CloneArray 2#usize core.clone.CloneUsize).clone x = ok x := fun x => by
      obtain ⟨x', hx', heq⟩ := I2.spec_to_ok29
        (core.array.CloneArray.clone_spec core.clone.CloneUsize x (fun _ _ => rfl))
      simpa [heq] using hx'
    obtain ⟨vals0, hvals0, hvals0_len⟩ := from_elem_total_s6 _ hcl_q _ 1024#usize
    obtain ⟨arity0, harity0, harity0_len⟩ := from_elem_total_s6 _ hcl_u _ 1024#usize
    rw [hvals0, harity0]
    simp only [bind_tc_eq, bind_ok]
    have hsp :
        host_semantic.lean_copy_row_values_loop trace lambda reg vals0 arity0 none 0#usize
          ⦃ p => p.1.val.length = 1024 ∧ ∀ e, p.2 = some e → e = r1_wire.Error.Public ⦄ := by
      unfold host_semantic.lean_copy_row_values_loop
      apply loop.spec_decr_nat
        (fun st : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize) ×
            alloc.vec.Vec (Array Usize 2#usize) × Option r1_wire.Error × Usize =>
          136 - st.2.2.2.val)
        (fun st => st.2.2.2.val ≤ 136 ∧ st.1.val.length = 1024 ∧ st.2.1.val.length = 1024 ∧
          ∀ e, st.2.2.1 = some e → e = r1_wire.Error.Public)
      · rintro ⟨vals, arity, fail, k⟩ ⟨hk, hvlen, halen, hferr⟩
        dsimp only at hk hvlen halen hferr
        unfold host_semantic.lean_copy_row_values_loop.body
        by_cases hlt : k < alloc.vec.Vec.len reg
        · have hlt_v : k.val < 136 := by
            have : k.val < reg.val.length := by simpa [alloc.vec.Vec.len] using hlt
            omega
          simp only [hlt, ↓reduceIte]
          cases fail with
          | some e =>
            simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, spec_ok]
            exact ⟨hvlen, hferr⟩
          | none =>
            simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
            have hk_r : k.val < reg.slice.val.length := by change k.val < reg.val.length; omega
            obtain ⟨link, hlink, _⟩ := slice_idx_ok reg.slice k hk_r
            have hvlink : alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyLinkV1) reg k = ok link := by
              simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
                core.slice.index.Usize.index, alloc.vec.Vec.deref] using hlink
            obtain ⟨r1, vals1, arity1, hadd, hv1, ha1, he1⟩ :=
              add_copy_link_total_any platform trace vals arity hvlen halen link lambda
            simp only [hvlink, hadd, bind_tc_eq, bind_ok]
            have hstep := usize_wrapping_add_1_s6 platform k (by omega)
            have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
            have hmod : (k.val + 1) % Usize.size = k.val + 1 := Nat.mod_eq_of_lt (by omega)
            cases r1 with
            | Ok _ =>
              simp [lift, bind_tc_eq, bind_ok, spec_ok, hmod]
              exact ⟨by omega, hv1, ha1, by omega⟩
            | Err e =>
              simp [lift, bind_tc_eq, bind_ok, spec_ok, hmod]
              exact ⟨by omega, hv1, ha1, he1 e rfl, by omega⟩
        · simp only [hlt, ↓reduceIte, spec_ok]
          exact ⟨hvlen, hferr⟩
      · dsimp only
        exact ⟨by simp, by omega, by omega, fun _ h => by cases h⟩
    obtain ⟨⟨vals1, fail⟩, hloop, hv1_len, hfail_err⟩ := I2.spec_to_ok29 hsp
    rw [hloop]
    simp only [bind_tc_eq, bind_ok]
    cases fail with
    | none =>
      refine ⟨core.result.Result.Ok vals1, rfl, ?_, ?_⟩
      · intro _ h; cases h; exact hv1_len
      · intro _ h; cases h
    | some e =>
      refine ⟨core.result.Result.Err e, rfl, ?_, ?_⟩
      · intro _ h; cases h
      · intro e' h; cases h; exact hfail_err e rfl

private theorem row_clear_total_any (platform : I1.PlatformWord64)
    (sides : Array (Array aspis_core.field.QM31 2#usize) 2#usize)
    (chi : aspis_core.field.QM31) :
    ∃ b, host_semantic.row_clear sides chi = ok b := by
  have h2 : (2#usize).val = 2 := rfl
  have hs_len : sides.val.length = 2 := by simpa [h2] using sides.property
  have hinner : ∀ (side : Usize), side.val < 2 → ∀ (cl : Bool),
      ∃ b, host_semantic.row_clear_loop0_loop0 sides chi cl side 0#usize = ok b := by
    intro side hside cl
    have hsp : host_semantic.row_clear_loop0_loop0 sides chi cl side 0#usize ⦃ _ => True ⦄ := by
      unfold host_semantic.row_clear_loop0_loop0
      apply loop.spec_decr_nat (fun st : Bool × Usize => 2 - st.2.val) (fun st => st.2.val ≤ 2)
      · rintro ⟨c, sl⟩ hsl
        unfold host_semantic.row_clear_loop0_loop0.body
        by_cases hlt : sl < 2#usize
        · have hlt_v : sl.val < 2 := by change sl.val < (2#usize).val at hlt; omega
          simp only [hlt, ↓reduceIte]
          obtain ⟨a, ha, _⟩ := arr_idx_ok sides side (by omega)
          have ha_len : a.val.length = 2 := by simpa [h2] using a.property
          obtain ⟨q, hq, _⟩ := arr_idx_ok a sl (by omega)
          obtain ⟨b, hb⟩ := qm31_ne_total_any chi q
          have hstep := usize_wrapping_add_1_s6 platform sl (by omega)
          simp only [ha, hq, hb, lift, bind_tc_eq, bind_ok, spec_ok]
          exact ⟨by omega, by omega⟩
        · simp only [hlt, ↓reduceIte, spec_ok]
      · simp
    obtain ⟨b, hb, _⟩ := I2.spec_to_ok29 hsp
    exact ⟨b, hb⟩
  have hsp : host_semantic.row_clear sides chi ⦃ _ => True ⦄ := by
    unfold host_semantic.row_clear host_semantic.row_clear_loop0
    apply loop.spec_decr_nat (fun st : Bool × Usize => 2 - st.2.val) (fun st => st.2.val ≤ 2)
    · rintro ⟨c, side⟩ hside
      unfold host_semantic.row_clear_loop0.body
      by_cases hlt : side < 2#usize
      · have hlt_v : side.val < 2 := by change side.val < (2#usize).val at hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨c1, hc1⟩ := hinner side hlt_v c
        have hstep := usize_wrapping_add_1_s6 platform side (by omega)
        simp only [hc1, lift, bind_tc_eq, bind_ok, spec_ok]
        exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
    · simp
  obtain ⟨b, hb, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨b, hb⟩

private theorem rows_clear_total_any (platform : I1.PlatformWord64)
    (values : alloc.vec.Vec (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
    (hvals : values.val.length = 1024)
    (masks : Array U16 64#usize) (chi : aspis_core.field.QM31) :
    ∃ b, host_semantic.rows_clear values masks chi = ok b := by
  have h64 : (64#usize).val = 64 := rfl
  have hm_len : masks.val.length = 64 := by simpa [h64] using masks.property
  have hsp : host_semantic.rows_clear values masks chi ⦃ _ => True ⦄ := by
    unfold host_semantic.rows_clear host_semantic.rows_clear_loop
    apply loop.spec_decr_nat
      (fun st : Bool × Usize × U32 => 1024 - st.2.1.val)
      (fun st => st.2.1.val ≤ 1024)
    · rintro ⟨cl, row, row32⟩ hrow
      unfold host_semantic.rows_clear_loop.body
      by_cases hlt : row < alloc.vec.Vec.len values
      · have hlt_v : row.val < 1024 := by
          have : row.val < values.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        have hrow_v : row.val < values.slice.val.length := by change row.val < values.val.length; omega
        obtain ⟨a, ha, _⟩ := slice_idx_ok values.slice row hrow_v
        have hva : alloc.vec.Vec.index
            (core.slice.index.SliceIndexUsizeSlice (Array (Array aspis_core.field.QM31 2#usize) 2#usize))
            values row = ok a := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using ha
        have hshr_lt : (Std.Usize.wrapping_shr row 4#u32).val < 64 :=
          usize_wrapping_shr_4_lt64 platform row hlt_v
        let idx64 := Std.Usize.wrapping_shr row 4#u32
        have hidx64_lt : idx64.val < 64 := hshr_lt
        obtain ⟨m, hm, _⟩ := arr_idx_ok masks idx64 (by omega)
        have hmc : ∃ b, host_semantic.masked_row_clear masks a row row32 chi = ok b := by
          unfold host_semantic.masked_row_clear
          simp only [lift, bind_tc_eq, bind_ok]
          rw [hm]
          simp only [lift, bind_tc_eq, bind_ok]
          split_ifs
          · exact ⟨true, rfl⟩
          · exact row_clear_total_any platform a chi
        obtain ⟨b, hb⟩ := hmc
        have hstep := usize_wrapping_add_1_s6 platform row (by omega)
        simp only [hva, hb, lift, bind_tc_eq, bind_ok, spec_ok]
        exact ⟨by omega, by omega⟩
      · simp only [hlt, ↓reduceIte, spec_ok]
    · simp
  obtain ⟨b, hb, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨b, hb⟩

/-- Unconditional totality of `host_semantic.no_pole`; any error is `r1_wire.Error.Public`. -/
theorem host_semantic_no_pole_total
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (compiled : I1.Compilation) (lambda chi : aspis_core.field.QM31) :
    ∃ r, host_semantic.no_pole compiled lambda chi = ok r ∧
      (∀ e, r = .Err e → e = r1_wire.Error.Public) := by
  unfold host_semantic.no_pole
  obtain ⟨rv, hrv, hv_len, hv_err⟩ :=
    lean_copy_row_values_total_any platform contents reserve72 compiled.trace lambda
  rw [hrv]
  simp only [bind_tc_eq, bind_ok]
  cases rv with
  | Err e =>
    refine ⟨.Err e, ?_, fun e' h => by cases h; exact hv_err e rfl⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
  | Ok vals =>
    obtain ⟨masks, hmasks⟩ := pool_v1_pair_forest_copy_active_row_masks_v1_total platform
      contents reserve72 sortTotal sortAdopted dedupTotal dedupAdopted
    obtain ⟨b, hb⟩ := rows_clear_total_any platform vals (hv_len vals rfl) masks chi
    refine ⟨.Ok b, ?_, fun _ h => nomatch h⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, hmasks, core.result.Result.map_err,
      hb, bind_tc_eq, bind_ok]

/-! ## 6. `pool_v1_pair_forest_copy_rows_v1`, `build_copy_logup_helper`, and `closure_1.call_once` Totality -/

private theorem copy_weight_total_any
    (weight : PoolV1PairCopyWeightV1) (append_index : U64) (variant : PoolV1PairTraceVariantV1) :
    ∃ m, copy_weight weight append_index variant = ok m := by
  unfold copy_weight
  cases weight <;> simp only [lift, bind_tc_eq, bind_ok]
  · exact ⟨_, rfl⟩
  · cases variant <;>
      simp [PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq]
  · cases variant <;>
      simp [PoolV1PairTraceVariantV1.Insts.CoreCmpPartialEqPoolV1PairTraceVariantV1.eq]
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem first_zero_weight_total_any (_platform : I1.PlatformWord64)
    (weights : Array aspis_core.field.M31 2#usize) :
    ∃ o, first_zero_weight weights = ok o ∧ ∀ idx, o = some idx → idx.val < 2 := by
  have h0 : (0#usize).val = 0 := rfl
  have h1 : (1#usize).val = 1 := rfl
  have h2 : (2#usize).val = 2 := rfl
  have hlen : weights.val.length = 2 := by simpa [h2] using weights.property
  unfold first_zero_weight
  obtain ⟨m0, hm0, _⟩ := arr_idx_ok weights 0#usize (by omega)
  obtain ⟨m1, hm1, _⟩ := arr_idx_ok weights 1#usize (by omega)
  simp only [hm0, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
  split_ifs with hz0
  · exact ⟨some 0#usize, rfl, fun _ h => by cases h; omega⟩
  · simp only [hm1, aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq, bind_tc_eq, bind_ok]
    split_ifs with hz1
    · exact ⟨some 1#usize, rfl, fun _ h => by cases h; omega⟩
    · exact ⟨none, rfl, fun _ h => nomatch h⟩

private theorem place_copy_endpoint_total (platform : I1.PlatformWord64)
    (rows : Slice aspis_statement.logup.CopyLogUpRow) (hrows_len : rows.val.length = 1024)
    (trace : PoolV1PairForestTraceV1)
    (tag : aspis_core.field.M31) (tuple : PoolV1PairCopyTupleV1)
    (hrow_lt : tuple.row.val < 1024)
    (htuple : ∃ a, tuple_value trace tuple = ok a)
    (producer : Bool) (weight : aspis_core.field.M31) (lambda : aspis_core.field.QM31) :
    ∃ r rows1,
      place_copy_endpoint rows trace tag tuple producer weight lambda = ok (r, rows1) ∧
      rows1.val.length = 1024 := by
  have h2 : (2#usize).val = 2 := rfl
  have hcast : (UScalar.cast .Usize tuple.row).val = tuple.row.val := I3.cast_usize_val25 tuple.row
  unfold place_copy_endpoint
  simp only [lift, bind_tc_eq, bind_ok]
  obtain ⟨⟨row_v, back⟩, hp, _, hp_back⟩ := slice_idx_mut_ok rows (UScalar.cast .Usize tuple.row) (by omega)
  rw [hp]
  simp only [bind_tc_eq, bind_ok]
  cases producer
  · obtain ⟨o, ho, ho_lt⟩ := first_zero_weight_total_any platform row_v.consumer_weights
    simp [ho, bind_tc_eq, bind_ok]
    cases o with
    | none =>
      refine ⟨.Err PoolV1PairTraceErrorV1.CopyLayout, back row_v, rfl, ?_⟩
      rw [hp_back]; simp [hrows_len]
    | some found =>
      have hf_lt : found.val < 2 := ho_lt found rfl
      obtain ⟨a, ha⟩ := htuple
      obtain ⟨q, hq⟩ := compress_tagged_tuple_total_any tag (Array.to_slice a) lambda
      have hv_len : row_v.consumer_values.val.length = 2 := by simpa [h2] using row_v.consumer_values.property
      have hw_len : row_v.consumer_weights.val.length = 2 := by simpa [h2] using row_v.consumer_weights.property
      obtain ⟨a1, ha1, _⟩ := arr_upd_ok row_v.consumer_values found q (by omega)
      obtain ⟨a2, ha2, _⟩ := arr_upd_ok row_v.consumer_weights found weight (by omega)
      refine ⟨.Ok (), back { row_v with consumer_values := a1, consumer_weights := a2 }, ?_, ?_⟩
      · simp [ha, lift, hq, ha1, ha2, bind_tc_eq, bind_ok]
      · rw [hp_back, List.length_set, hrows_len]
  · obtain ⟨o, ho, ho_lt⟩ := first_zero_weight_total_any platform row_v.producer_weights
    simp [ho, bind_tc_eq, bind_ok]
    cases o with
    | none =>
      refine ⟨.Err PoolV1PairTraceErrorV1.CopyLayout, back row_v, rfl, ?_⟩
      rw [hp_back, List.length_set, hrows_len]
    | some found =>
      have hf_lt : found.val < 2 := ho_lt found rfl
      obtain ⟨a, ha⟩ := htuple
      obtain ⟨q, hq⟩ := compress_tagged_tuple_total_any tag (Array.to_slice a) lambda
      have hv_len : row_v.producer_values.val.length = 2 := by simpa [h2] using row_v.producer_values.property
      have hw_len : row_v.producer_weights.val.length = 2 := by simpa [h2] using row_v.producer_weights.property
      obtain ⟨a1, ha1, _⟩ := arr_upd_ok row_v.producer_values found q (by omega)
      obtain ⟨a2, ha2, _⟩ := arr_upd_ok row_v.producer_weights found weight (by omega)
      refine ⟨.Ok (), back { row_v with producer_values := a1, producer_weights := a2 }, ?_, ?_⟩
      · simp [ha, lift, hq, ha1, ha2, bind_tc_eq, bind_ok]
      · rw [hp_back, List.length_set, hrows_len]

/-- Totality of `pool_v1_pair_forest_copy_rows_v1` for a canonical compilation. -/
theorem pool_v1_pair_forest_copy_rows_v1_total
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (compiled : I1.Compilation) (hcan : I1.CanonicalCompilation compiled)
    (append_index : U64) (lambda : aspis_core.field.QM31) :
    ∃ r, pool_v1_pair_forest_copy_rows_v1 compiled.trace append_index lambda = ok r ∧
      ∀ rows, r = .Ok rows → rows.val.length = 1024 := by
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold pool_v1_pair_forest_copy_rows_v1
  have hcl_row : ∀ x : aspis_statement.logup.CopyLogUpRow,
      aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone.clone x = ok x := by
    intro x
    unfold aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone.clone
    obtain ⟨p1, hp1, e1⟩ := I2.spec_to_ok29
      (core.array.CloneArray.clone_spec aspis_core.field.QM31.Insts.CoreCloneClone x.producer_values
        (fun _ _ => rfl))
    obtain ⟨p2, hp2, e2⟩ := I2.spec_to_ok29
      (core.array.CloneArray.clone_spec aspis_core.field.M31.Insts.CoreCloneClone x.producer_weights
        (fun _ _ => rfl))
    obtain ⟨p3, hp3, e3⟩ := I2.spec_to_ok29
      (core.array.CloneArray.clone_spec aspis_core.field.QM31.Insts.CoreCloneClone x.consumer_values
        (fun _ _ => rfl))
    obtain ⟨p4, hp4, e4⟩ := I2.spec_to_ok29
      (core.array.CloneArray.clone_spec aspis_core.field.M31.Insts.CoreCloneClone x.consumer_weights
        (fun _ _ => rfl))
    have h1 : (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone).clone
        x.producer_values = ok x.producer_values := by simpa [e1] using hp1
    have h2 : (core.clone.CloneArray 2#usize aspis_core.field.M31.Insts.CoreCloneClone).clone
        x.producer_weights = ok x.producer_weights := by simpa [e2] using hp2
    have h3 : (core.clone.CloneArray 2#usize aspis_core.field.QM31.Insts.CoreCloneClone).clone
        x.consumer_values = ok x.consumer_values := by simpa [e3] using hp3
    have h4 : (core.clone.CloneArray 2#usize aspis_core.field.M31.Insts.CoreCloneClone).clone
        x.consumer_weights = ok x.consumer_weights := by simpa [e4] using hp4
    simp only [h1, h2, h3, h4, bind_tc_eq, bind_ok]
  let initRow : aspis_statement.logup.CopyLogUpRow := {
    producer_values := Array.repeat 2#usize aspis_core.field.QM31.ZERO,
    producer_weights := Array.repeat 2#usize aspis_core.field.M31.ZERO,
    consumer_values := Array.repeat 2#usize aspis_core.field.QM31.ZERO,
    consumer_weights := Array.repeat 2#usize aspis_core.field.M31.ZERO
  }
  obtain ⟨rows0, hrows0, hrows0_len⟩ := from_elem_total_s6
    aspis_statement.logup.CopyLogUpRow.Insts.CoreCloneClone hcl_row initRow 1024#usize
  obtain ⟨rreg, hreg⟩ := build_pool_v1_pair_forest_copy_registry_v1_total platform contents reserve72
  dsimp only
  rw [hrows0, hreg]
  simp only [bind_tc_eq, bind_ok]
  cases rreg with
  | Err e =>
    refine ⟨core.result.Result.Err e, ?_, fun _ h => nomatch h⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
  | Ok reg =>
    obtain ⟨hreg_len, hreg_links⟩ :=
      I3.registry_equals_copy_links25 platform contents reserve72 reg hreg
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_eq, bind_ok]
    have hsp :
        pool_v1_pair_forest_copy_rows_v1_loop compiled.trace append_index lambda rows0 reg none 0#usize
          ⦃ p => p.1.val.length = 1024 ⦄ := by
      unfold pool_v1_pair_forest_copy_rows_v1_loop
      apply loop.spec_decr_nat
        (fun st : alloc.vec.Vec aspis_statement.logup.CopyLogUpRow ×
            Option PoolV1PairTraceErrorV1 × Usize => 136 - st.2.2.val)
        (fun st => st.2.2.val ≤ 136 ∧ st.1.val.length = 1024)
      · rintro ⟨rows, fail, idx⟩ ⟨hidx, hrlen⟩
        dsimp only at hidx hrlen
        unfold pool_v1_pair_forest_copy_rows_v1_loop.body
        by_cases hlt : idx < alloc.vec.Vec.len reg
        · have hlt_v : idx.val < 136 := by
            have : idx.val < reg.val.length := by simpa [alloc.vec.Vec.len] using hlt
            omega
          simp only [hlt, ↓reduceIte]
          cases fail with
          | some e =>
            simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte, spec_ok]
            exact hrlen
          | none =>
            simp only [core.option.Option.is_none, Option.isNone, ↓reduceIte]
            obtain ⟨s, link, _, hsk, hrk, _, hl25, _⟩ := hreg_links idx.val hlt_v
            have hidx_r : idx.val < reg.slice.val.length := by change idx.val < reg.val.length; omega
            obtain ⟨link', hlink', hlink'_v⟩ := slice_idx_ok reg.slice idx hidx_r
            have hlink_eq : link' = link := by
              have hget : reg.val[idx.val]? = some link' := by
                rw [List.getElem?_eq_getElem (by omega)]
                exact congrArg some hlink'_v.symm
              exact Option.some.inj (hget.symm.trans hrk)
            subst hlink_eq
            have hvlink : alloc.vec.Vec.index
                (core.slice.index.SliceIndexUsizeSlice PoolV1PairCopyLinkV1) reg idx = ok link' := by
              simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
                core.slice.index.Usize.index, alloc.vec.Vec.deref] using hlink'
            obtain ⟨wt, hwt⟩ := copy_weight_total_any link'.weight append_index compiled.trace.variant
            have hs_mem : s ∈ I2.forestModelRows10 := List.mem_of_getElem? hsk
            obtain ⟨hprow, hcrow, _, _, _⟩ := I3.forest_rows_ok25 s hs_mem
            obtain ⟨⟨hc1, hc2⟩, ⟨h81, h82⟩, ⟨hst1, hst2⟩⟩ := I3.params25_side s
            have hprow_eq : link'.producer.row = s.producer_row := by
              obtain ⟨_, _, hte⟩ := I2.tuple_cells_bank _ _ _ _ _ hl25.2.2.2.2.1
              rw [hte]; dsimp only; exact I2.u16_usize_roundtrip10 s.producer_row
            have hcrow_eq : link'.consumer.row = s.consumer_row := by
              obtain ⟨_, _, hte⟩ := I2.tuple_cells_bank _ _ _ _ _ hl25.2.2.2.2.2
              rw [hte]; dsimp only; exact I2.u16_usize_roundtrip10 s.consumer_row
            have htp_tot : ∃ a, tuple_value compiled.trace link'.producer = ok a := by
              obtain ⟨a, ha, _⟩ := I3.tuple_value_canon25 platform compiled.trace hcan.1 hcan.2.1
                (UScalar.cast .Usize s.producer_row) (I3.params25 s).ps (I3.params25 s).pc
                (I3.params25 s).pt link'.producer
                (by rw [I3.cast_usize_val25]; exact hprow) hc1 h81 hst1 hl25.2.2.2.2.1
              exact ⟨a, ha⟩
            have htc_tot : ∃ a, tuple_value compiled.trace link'.consumer = ok a := by
              obtain ⟨a, ha, _⟩ := I3.tuple_value_canon25 platform compiled.trace hcan.1 hcan.2.1
                (UScalar.cast .Usize s.consumer_row) (I3.params25 s).cs (I3.params25 s).cc
                (I3.params25 s).ct link'.consumer
                (by rw [I3.cast_usize_val25]; exact hcrow) hc2 h82 hst2 hl25.2.2.2.2.2
              exact ⟨a, ha⟩
            have hplace : ∃ r1 s1,
                place_copy_link rows.slice compiled.trace link' wt lambda =
                  ok (r1, s1) ∧ s1.val.length = 1024 := by
              unfold place_copy_link
              obtain ⟨rp, sp1, hsp1, hsp1_len⟩ := place_copy_endpoint_total platform
                rows.slice hrlen compiled.trace link'.tag link'.producer
                (by rw [hprow_eq]; exact hprow) htp_tot true wt lambda
              rw [hsp1]; simp only [bind_tc_eq, bind_ok]
              cases rp with
              | Err e =>
                refine ⟨.Err e, sp1, ?_, hsp1_len⟩
                simp [core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
              | Ok _ =>
                obtain ⟨r2, s2, hs2, hs2_len⟩ := place_copy_endpoint_total platform sp1 hsp1_len
                  compiled.trace link'.tag link'.consumer (by rw [hcrow_eq]; exact hcrow) htc_tot
                  false wt lambda
                exact ⟨r2, s2, by simp [core.result.Result.Insts.CoreOpsTry.branch,
                  bind_tc_eq, bind_ok, hs2], hs2_len⟩
            obtain ⟨r1, s1, hs1, hs1_len⟩ := hplace
            have hstep := usize_wrapping_add_1_s6 platform idx (by omega)
            have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
            have hmod : (idx.val + 1) % Usize.size = idx.val + 1 := Nat.mod_eq_of_lt (by omega)
            simp [hvlink, hwt, lift, alloc.vec.Vec.deref_mut, hs1, bind_tc_eq, bind_ok]
            cases r1 with
            | Ok _ =>
              simp [lift, bind_tc_eq, bind_ok, spec_ok, hmod]
              exact ⟨by omega, hs1_len, by omega⟩
            | Err e =>
              simp [lift, bind_tc_eq, bind_ok, spec_ok, hmod]
              exact ⟨by omega, hs1_len, by omega⟩
        · simp only [hlt, ↓reduceIte, spec_ok]
          exact hrlen
      · dsimp only; exact ⟨by simp, by omega⟩
    obtain ⟨⟨rows1, fail⟩, hloop, hr1_len⟩ := I2.spec_to_ok29 hsp
    rw [hloop]
    simp only [bind_tc_eq, bind_ok]
    cases fail with
    | none =>
      refine ⟨core.result.Result.Ok rows1, rfl, ?_⟩
      intro _ h; cases h; exact hr1_len
    | some e =>
      refine ⟨core.result.Result.Err e, rfl, ?_⟩
      intro _ h; cases h

private theorem copy_logup_helper_term_total
    (chi endpoint : aspis_core.field.QM31)
    (hchi : PVQM31.CanonQM31 chi) (hend : PVQM31.CanonQM31 endpoint)
    (weight : aspis_core.field.M31) (row : Usize) (side : aspis_statement.logup.LogUpSide) :
    ∃ r, aspis_statement.logup.copy_logup_helper_term chi endpoint weight row side = ok r := by
  unfold aspis_statement.logup.copy_logup_helper_term
  obtain ⟨q, hq, cq, _⟩ := PVQM31.qm31_sub_refines chi endpoint hchi hend
  rw [hq]
  simp only [bind_tc_eq, bind_ok]
  by_cases hz : PVQM31.absQM31 q = 0
  · rw [PVQM31.qm31_try_inv_abs_zero_none q cq hz]
    exact ⟨core.result.Result.Err (aspis_statement.logup.LogUpError.ActivePole row side),
      by simp only [bind_tc_eq, bind_ok]⟩
  · obtain ⟨inv, hinv, _, _⟩ := PVQM31.qm31_try_inv_refines q cq hz
    rw [hinv]
    simp only [bind_tc_eq, bind_ok]
    obtain ⟨q1, hq1⟩ := qm31_mul_m31_total_any inv weight
    exact ⟨core.result.Result.Ok q1, by simp only [hq1, bind_tc_eq, bind_ok]⟩

private theorem copy_logup_helper_row_total (_platform : I1.PlatformWord64)
    (row : aspis_statement.logup.CopyLogUpRow) (hrc : I3.RowValuesCanon row)
    (row_index : Usize) (chi : aspis_core.field.QM31) (hchi : PVQM31.CanonQM31 chi) :
    ∃ r, aspis_statement.logup.copy_logup_helper_row row row_index chi = ok r := by
  have h2 : (2#usize).val = 2 := rfl
  have hidx_arr : ∀ {T : Type} (a : Array T 2#usize) (i : Usize), i.val < 2 →
      ∃ x, Array.index_usize a i = ok x ∧ x ∈ a.val := by
    intro T a i hi
    have hlen : a.val.length = 2 := by simpa [h2] using a.property
    obtain ⟨x, hx, hxv⟩ := arr_idx_ok a i (by omega)
    exact ⟨x, hx, by rw [hxv]; exact List.getElem_mem (by omega)⟩
  obtain ⟨pw0, hpw0, _⟩ := hidx_arr row.producer_weights 0#usize (by decide)
  obtain ⟨pw1, hpw1, _⟩ := hidx_arr row.producer_weights 1#usize (by decide)
  obtain ⟨cw0, hcw0, _⟩ := hidx_arr row.consumer_weights 0#usize (by decide)
  obtain ⟨cw1, hcw1, _⟩ := hidx_arr row.consumer_weights 1#usize (by decide)
  obtain ⟨pv0, hpv0, hpv0m⟩ := hidx_arr row.producer_values 0#usize (by decide)
  obtain ⟨pv1, hpv1, hpv1m⟩ := hidx_arr row.producer_values 1#usize (by decide)
  obtain ⟨cv0, hcv0, hcv0m⟩ := hidx_arr row.consumer_values 0#usize (by decide)
  obtain ⟨cv1, hcv1, hcv1m⟩ := hidx_arr row.consumer_values 1#usize (by decide)
  obtain ⟨bp0, hbp0⟩ := m31_ne_total_any pw0 aspis_core.field.M31.ZERO
  obtain ⟨bp1, hbp1⟩ := m31_ne_total_any pw1 aspis_core.field.M31.ZERO
  obtain ⟨bc0, hbc0⟩ := m31_ne_total_any cw0 aspis_core.field.M31.ZERO
  obtain ⟨bc1, hbc1⟩ := m31_ne_total_any cw1 aspis_core.field.M31.ZERO
  obtain ⟨tp0, htp0⟩ := copy_logup_helper_term_total chi pv0 hchi (hrc.1 pv0 hpv0m) pw0 row_index .Producer
  obtain ⟨tp1, htp1⟩ := copy_logup_helper_term_total chi pv1 hchi (hrc.1 pv1 hpv1m) pw1 row_index .Producer
  obtain ⟨tc0, htc0⟩ := copy_logup_helper_term_total chi cv0 hchi (hrc.2 cv0 hcv0m) cw0 row_index .Consumer
  obtain ⟨tc1, htc1⟩ := copy_logup_helper_term_total chi cv1 hchi (hrc.2 cv1 hcv1m) cw1 row_index .Consumer
  have step_end : ∀ acc,
      ∃ r : core.result.Result aspis_core.field.QM31 aspis_statement.logup.LogUpError,
        (do
          let m3 ← Array.index_usize row.consumer_weights 1#usize
          let b3 ← core.cmp.PartialEq.ne.trait_default
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
          if b3 then
            let q3 ← Array.index_usize row.consumer_values 1#usize
            let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
            let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
            match cf3 with
            | .Continue val3 =>
              let v3 ← aspis_core.field.QM31.sub acc val3
              ok (core.result.Result.Ok v3)
            | .Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
          else ok (core.result.Result.Ok acc)) = ok r := by
    intro acc
    simp only [hcw1, hbc1, bind_tc_eq, bind_ok]
    cases bc1
    · exact ⟨core.result.Result.Ok acc, rfl⟩
    · simp only [↓reduceIte, hcv1, htc1, bind_tc_eq, bind_ok]
      cases tc1 with
      | Err e =>
        exact ⟨core.result.Result.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]⟩
      | Ok v =>
        obtain ⟨v3, hv3⟩ := qm31_sub_total_any acc v
        exact ⟨core.result.Result.Ok v3, by
          simp only [core.result.Result.Insts.CoreOpsTry.branch, hv3, bind_tc_eq, bind_ok]⟩
  have step_c0 : ∀ acc,
      ∃ r : core.result.Result aspis_core.field.QM31 aspis_statement.logup.LogUpError,
        (do
          let m2 ← Array.index_usize row.consumer_weights 0#usize
          let b2 ← core.cmp.PartialEq.ne.trait_default
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m2 aspis_core.field.M31.ZERO
          if b2 then
            let q2 ← Array.index_usize row.consumer_values 0#usize
            let r2 ← aspis_statement.logup.copy_logup_helper_term chi q2 m2 row_index .Consumer
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | .Continue val2 =>
              let v2 ← aspis_core.field.QM31.sub acc val2
              let m3 ← Array.index_usize row.consumer_weights 1#usize
              let b3 ← core.cmp.PartialEq.ne.trait_default
                aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
              if b3 then
                let q3 ← Array.index_usize row.consumer_values 1#usize
                let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | .Continue val3 =>
                  let v3 ← aspis_core.field.QM31.sub v2 val3
                  ok (core.result.Result.Ok v3)
                | .Break res =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
              else ok (core.result.Result.Ok v2)
            | .Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
          else
            let m3 ← Array.index_usize row.consumer_weights 1#usize
            let b3 ← core.cmp.PartialEq.ne.trait_default
              aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
            if b3 then
              let q3 ← Array.index_usize row.consumer_values 1#usize
              let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
              let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
              match cf3 with
              | .Continue val3 =>
                let v3 ← aspis_core.field.QM31.sub acc val3
                ok (core.result.Result.Ok v3)
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
            else ok (core.result.Result.Ok acc)) = ok r := by
    intro acc
    simp only [hcw0, hbc0, bind_tc_eq, bind_ok]
    cases bc0
    · exact step_end acc
    · simp only [↓reduceIte, hcv0, htc0, bind_tc_eq, bind_ok]
      cases tc0 with
      | Err e =>
        exact ⟨core.result.Result.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]⟩
      | Ok v =>
        obtain ⟨v2, hv2⟩ := qm31_sub_total_any acc v
        simp only [core.result.Result.Insts.CoreOpsTry.branch, hv2, bind_tc_eq, bind_ok]
        exact step_end v2
  have step_p1 : ∀ acc,
      ∃ r : core.result.Result aspis_core.field.QM31 aspis_statement.logup.LogUpError,
        (do
          let m1 ← Array.index_usize row.producer_weights 1#usize
          let b1 ← core.cmp.PartialEq.ne.trait_default
            aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m1 aspis_core.field.M31.ZERO
          if b1 then
            let q1 ← Array.index_usize row.producer_values 1#usize
            let r1 ← aspis_statement.logup.copy_logup_helper_term chi q1 m1 row_index .Producer
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | .Continue val1 =>
              let v1 ← aspis_core.field.QM31.add acc val1
              let m2 ← Array.index_usize row.consumer_weights 0#usize
              let b2 ← core.cmp.PartialEq.ne.trait_default
                aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m2 aspis_core.field.M31.ZERO
              if b2 then
                let q2 ← Array.index_usize row.consumer_values 0#usize
                let r2 ← aspis_statement.logup.copy_logup_helper_term chi q2 m2 row_index .Consumer
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | .Continue val2 =>
                  let v2 ← aspis_core.field.QM31.sub v1 val2
                  let m3 ← Array.index_usize row.consumer_weights 1#usize
                  let b3 ← core.cmp.PartialEq.ne.trait_default
                    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
                  if b3 then
                    let q3 ← Array.index_usize row.consumer_values 1#usize
                    let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                    let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                    match cf3 with
                    | .Continue val3 =>
                      let v3 ← aspis_core.field.QM31.sub v2 val3
                      ok (core.result.Result.Ok v3)
                    | .Break res =>
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                        aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
                  else ok (core.result.Result.Ok v2)
                | .Break res =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
              else
                let m3 ← Array.index_usize row.consumer_weights 1#usize
                let b3 ← core.cmp.PartialEq.ne.trait_default
                  aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
                if b3 then
                  let q3 ← Array.index_usize row.consumer_values 1#usize
                  let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | .Continue val3 =>
                    let v3 ← aspis_core.field.QM31.sub v1 val3
                    ok (core.result.Result.Ok v3)
                  | .Break res =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
                else ok (core.result.Result.Ok v1)
            | .Break res =>
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
          else
            let m2 ← Array.index_usize row.consumer_weights 0#usize
            let b2 ← core.cmp.PartialEq.ne.trait_default
              aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m2 aspis_core.field.M31.ZERO
            if b2 then
              let q2 ← Array.index_usize row.consumer_values 0#usize
              let r2 ← aspis_statement.logup.copy_logup_helper_term chi q2 m2 row_index .Consumer
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | .Continue val2 =>
                let v2 ← aspis_core.field.QM31.sub acc val2
                let m3 ← Array.index_usize row.consumer_weights 1#usize
                let b3 ← core.cmp.PartialEq.ne.trait_default
                  aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
                if b3 then
                  let q3 ← Array.index_usize row.consumer_values 1#usize
                  let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                  match cf3 with
                  | .Continue val3 =>
                    let v3 ← aspis_core.field.QM31.sub v2 val3
                    ok (core.result.Result.Ok v3)
                  | .Break res =>
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
                else ok (core.result.Result.Ok v2)
              | .Break res =>
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
            else
              let m3 ← Array.index_usize row.consumer_weights 1#usize
              let b3 ← core.cmp.PartialEq.ne.trait_default
                aspis_core.field.M31.Insts.CoreCmpPartialEqM31 m3 aspis_core.field.M31.ZERO
              if b3 then
                let q3 ← Array.index_usize row.consumer_values 1#usize
                let r3 ← aspis_statement.logup.copy_logup_helper_term chi q3 m3 row_index .Consumer
                let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
                match cf3 with
                | .Continue val3 =>
                  let v3 ← aspis_core.field.QM31.sub acc val3
                  ok (core.result.Result.Ok v3)
                | .Break res =>
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    aspis_core.field.QM31 (core.convert.FromSame aspis_statement.logup.LogUpError) res
              else ok (core.result.Result.Ok acc)) = ok r := by
    intro acc
    simp only [hpw1, hbp1, bind_tc_eq, bind_ok]
    cases bp1
    · exact step_c0 acc
    · simp only [↓reduceIte, hpv1, htp1, bind_tc_eq, bind_ok]
      cases tp1 with
      | Err e =>
        exact ⟨core.result.Result.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame, core.convert.FromSame.from]⟩
      | Ok v =>
        obtain ⟨v1, hv1⟩ := qm31_add_total_any acc v
        simp only [core.result.Result.Insts.CoreOpsTry.branch, hv1, bind_tc_eq, bind_ok]
        exact step_c0 v1
  unfold aspis_statement.logup.copy_logup_helper_row
  simp only [hpw0, hbp0, bind_tc_eq, bind_ok]
  cases bp0
  · exact step_p1 aspis_core.field.QM31.ZERO
  · simp only [↓reduceIte, hpv0, htp0, bind_tc_eq, bind_ok]
    cases tp0 with
    | Err e =>
      exact ⟨core.result.Result.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from]⟩
    | Ok v =>
      obtain ⟨v0, hv0⟩ := qm31_add_total_any aspis_core.field.QM31.ZERO v
      simp only [core.result.Result.Insts.CoreOpsTry.branch, hv0, bind_tc_eq, bind_ok]
      exact step_p1 v0

private theorem range_usize_next_lt (platform : I1.PlatformWord64)
    (iter : core.ops.range.Range Usize) (hend : iter.«end».val = 1024)
    (hlt : iter.start < iter.«end») :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (some iter.start, { start := iter.start.wrapping_add 1#usize, «end» := iter.«end» }) := by
  have hmax : 2 ^ 32 - 1 ≤ UScalar.max UScalarTy.Usize := PlatformWord.uscalar_usize_max_ge
  have hlt_v : iter.start.val < 1024 := by
    have : iter.start.val < iter.«end».val := hlt; omega
  have hstep_v := usize_wrapping_add_1_s6 platform iter.start (by omega)
  have h1 : (1#usize).val = 1 := rfl
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
  dsimp only [core.iter.range.UScalarStep]
  have hlt_b : liftFun2 core.cmp.impls.PartialOrdUsize.lt iter.start iter.«end» = ok true := by
    change ok (decide (iter.start < iter.«end»)) = ok true
    rw [decide_eq_true hlt]
  have hcl : core.clone.impls.CloneUsize.clone iter.start = iter.start := rfl
  have hstep : core.iter.range.UScalarStep.forward_checked iter.start 1#usize =
      ok (some (iter.start.wrapping_add 1#usize)) := by
    unfold core.iter.range.UScalarStep.forward_checked
    have hle : iter.start.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by omega
    rw [dif_pos hle]; congr 2; apply UScalar.eq_of_val_eq
    change iter.start.val + (1#usize).val = (iter.start.wrapping_add 1#usize).val; omega
  rw [hlt_b]; simp only [↓reduceIte, bind_tc_eq, bind_ok]
  rw [hcl, hstep]; simp only [bind_tc_eq, bind_ok]

private theorem range_usize_next_ge
    (iter : core.ops.range.Range Usize) (hge : ¬ iter.start < iter.«end») :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter =
      ok (none, iter) := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize
  dsimp only [core.iter.range.UScalarStep]
  have hlt_b : liftFun2 core.cmp.impls.PartialOrdUsize.lt iter.start iter.«end» = ok false := by
    change ok (decide (iter.start < iter.«end»)) = ok false
    rw [decide_eq_false hge]
  rw [hlt_b]; simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok]

/-- Totality of `aspis_statement.logup.build_copy_logup_helper` on canonical copy rows. -/
theorem build_copy_logup_helper_total (platform : I1.PlatformWord64)
    (rows : Slice aspis_statement.logup.CopyLogUpRow)
    (hlen : rows.val.length = 1024)
    (hrc : ∀ r ∈ rows.val, I3.RowValuesCanon r)
    (chi : aspis_core.field.QM31) (hchi : PVQM31.CanonQM31 chi) :
    ∃ r, aspis_statement.logup.build_copy_logup_helper rows chi = ok r := by
  unfold aspis_statement.logup.build_copy_logup_helper
  have hsp :
      aspis_statement.logup.build_copy_logup_helper_loop
        { start := 0#usize, «end» := Slice.len rows } rows chi
        (alloc.vec.Vec.with_capacity aspis_core.field.QM31 (Slice.len rows)) ⦃ _ => True ⦄ := by
    unfold aspis_statement.logup.build_copy_logup_helper_loop
    apply loop.spec_decr_nat
      (fun st : core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31 =>
        1024 - st.1.start.val)
      (fun st => st.1.«end».val = 1024 ∧ st.1.start.val ≤ 1024 ∧ st.2.val.length ≤ st.1.start.val)
    · rintro ⟨iter, helper⟩ ⟨hend, hstart, hhl⟩
      dsimp only at hend hstart hhl
      unfold aspis_statement.logup.build_copy_logup_helper_loop.body
      dsimp only
      by_cases hlt : iter.start < iter.«end»
      · have hlt_v : iter.start.val < 1024 := by
          have : iter.start.val < iter.«end».val := hlt; omega
        rw [range_usize_next_lt platform iter hend hlt]
        simp only [bind_tc_eq, bind_ok]
        obtain ⟨row, hrow, hrow_v⟩ := slice_idx_ok rows iter.start (by omega)
        have hrow_mem : row ∈ rows.val := by rw [hrow_v]; exact List.getElem_mem (by omega)
        obtain ⟨r, hr⟩ := copy_logup_helper_row_total platform row (hrc row hrow_mem) iter.start chi hchi
        simp [hrow, hr, bind_tc_eq, bind_ok]
        cases r with
        | Err e => simp [spec_ok]
        | Ok val =>
          have hcap : helper.length < Usize.max := by
            have hmax' : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
            have hlen_h : helper.length = helper.val.length := rfl
            omega
          obtain ⟨helper1, hh1, hh1_v⟩ := I2.spec_to_ok29
            (alloc.vec.Vec.push_spec helper val hcap)
          have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
          have hmod : (iter.start.val + 1) % Usize.size = iter.start.val + 1 :=
            Nat.mod_eq_of_lt (by omega)
          simp [hh1, bind_tc_eq, bind_ok, spec_ok, hmod]
          have hlen1 : helper1.val.length = helper.val.length + 1 := by simp [hh1_v]
          exact ⟨hend, by omega, by omega, by omega⟩
      · rw [range_usize_next_ge iter hlt]
        simp [bind_tc_eq, bind_ok, spec_ok]
    · exact ⟨by simpa [Slice.len] using hlen, by simp, by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨⟨helper1, fail⟩, hloop, _⟩ := I2.spec_to_ok29 hsp
  simp only [hloop, bind_tc_eq, bind_ok]
  cases fail <;> exact ⟨_, rfl⟩

/-- Complete totality and `s57HelperExact` branch-matching theorem for Stage 6's emitted
`host_semantic.build_with_material.closure_1.call_once`. -/
theorem closure_1_call_once_total
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
    (sortTotal : GlueSortUnstableU16Total)
    (sortAdopted : I3.StdSortUnstableU16Adopted16Nov)
    (dedupTotal : GlueVecDedupU16Total)
    (dedupAdopted : I3.StdVecDedupU16Adopted16Nov)
    (payment : I3.Payment32) (compiled : I1.Compilation)
    (hcomp : I3.CompileReturn32 payment compiled)
    (lam chi : aspis_core.field.QM31)
    (hlam : PVQM31.CanonQM31 lam) (hchi : PVQM31.CanonQM31 chi) :
    let fnOnceInst :=
      host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
        oracleDigest realBackendCommitments
    ∃ r,
      fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) = ok r ∧
      (∀ hv, r = .Ok hv →
        aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
          compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam chi = ok (.Ok hv) ∧
        s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .ok (qm31ListToQ4 hv.val)) ∧
      (∀ e, r = .Err e →
        (e = r1_wire.Error.ActivePole ∧
          s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .error .activePole) ∨
        (e = r1_wire.Error.Public ∧
          s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .error .publicError)) := by
  intro fnOnceInst
  have hcan : I1.CanonicalCompilation compiled := by
    cases payment with
    | PrivateTransfer p =>
      obtain ⟨w, ctx, s, hc⟩ := hcomp
      exact (I1.i1_target platform).1 p w ctx s compiled hc
    | Withdrawal p =>
      obtain ⟨w, ctx, s, hc⟩ := hcomp
      exact (I1.i1_target platform).2 p w ctx s compiled hc
  have htrans := public_transition_of_payment payment compiled
  have hq_lam : q4ToQM31 (qm31ToQ4 lam) = lam := q4ToQM31_qm31ToQ4_of_canon hlam
  have hq_chi : q4ToQM31 (qm31ToQ4 chi) = chi := q4ToQM31_qm31ToQ4_of_canon hchi
  obtain ⟨rnp, hrnp, hrnp_err⟩ :=
    host_semantic_no_pole_total platform contents reserve72 sortTotal sortAdopted
      dedupTotal dedupAdopted compiled lam chi
  have hcall_eq :
      fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
        (do
          let r ← host_semantic.no_pole compiled lam chi
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue val =>
            if val then
              let pvplpsv ←
                aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
                  (I3.publicOf32 payment compiled)
              let r1 ←
                aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
                  compiled.trace pvplpsv.live_snapshot.next_pair_index lam chi
              core.result.Result.map_err
                (host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error
                  oracleDigest realBackendCommitments) r1 ()
            else ok (.Err r1_wire.Error.ActivePole)
          | .Break res =>
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              (alloc.vec.Vec aspis_core.field.QM31) (core.convert.FromSame r1_wire.Error) res) := rfl
  have helper_match : ∀ res,
      fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) = ok res →
      (∀ hv, res = .Ok hv →
        s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .ok (qm31ListToQ4 hv.val)) ∧
      (res = .Err r1_wire.Error.ActivePole →
        s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .error .activePole) ∧
      (res = .Err r1_wire.Error.Public →
        s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .error .publicError) := by
    intro res hres
    have hres' :
        (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) = ok res := by
      rw [hq_lam, hq_chi]; exact hres
    refine ⟨?_, ?_, ?_⟩
    · intro hv hok; subst hok
      unfold s57HelperExact
      have hex : ∃ v, (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) = ok (.Ok v) := ⟨hv, hres'⟩
      dsimp only
      rw [dif_pos hex]
      have hch : Classical.choose hex = hv :=
        core.result.Result.Ok.inj (Result.ok_injective ((Classical.choose_spec hex).symm.trans hres'))
      rw [hch]
    · intro herr; subst herr
      unfold s57HelperExact
      have hnex : ¬ ∃ v, (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) = ok (.Ok v) := by
        rintro ⟨v, hv⟩
        have := Result.ok_injective (hv.symm.trans hres'); cases this
      dsimp only
      rw [dif_neg hnex, if_pos hres']
    · intro herr; subst herr
      unfold s57HelperExact
      have hnex : ¬ ∃ v, (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) = ok (.Ok v) := by
        rintro ⟨v, hv⟩
        have := Result.ok_injective (hv.symm.trans hres'); cases this
      have hnap : (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) ≠ ok (.Err r1_wire.Error.ActivePole) := by
        intro h
        have := Result.ok_injective (h.symm.trans hres'); cases this
      dsimp only
      rw [dif_neg hnex, if_neg hnap]
  cases rnp with
  | Err e =>
    have he : e = r1_wire.Error.Public := hrnp_err e rfl
    subst he
    have hok : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
        ok (.Err r1_wire.Error.Public) := by
      rw [hcall_eq, hrnp]
      simp only [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, core.convert.FromSame.from, bind_tc_eq, bind_ok]
    refine ⟨core.result.Result.Err r1_wire.Error.Public, hok, ?_, ?_⟩
    · intro _ h; cases h
    · intro e' h; cases h; exact Or.inr ⟨rfl, (helper_match _ hok).2.2 rfl⟩
  | Ok b =>
    cases b with
    | false =>
      have hok : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
          ok (.Err r1_wire.Error.ActivePole) := by
        rw [hcall_eq, hrnp]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, Bool.false_eq_true, ↓reduceIte,
          bind_tc_eq, bind_ok]
      refine ⟨core.result.Result.Err r1_wire.Error.ActivePole, hok, ?_, ?_⟩
      · intro _ h; cases h
      · intro e' h; cases h; exact Or.inl ⟨rfl, (helper_match _ hok).2.1 rfl⟩
    | true =>
      obtain ⟨rrows, hrows, hrows_len⟩ := pool_v1_pair_forest_copy_rows_v1_total platform
        contents reserve72 compiled hcan compiled.public_statement.live_snapshot.next_pair_index lam
      have hbh_total : ∃ r1,
          aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
            compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam chi = ok r1 := by
        unfold aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
        rw [hrows]
        simp only [bind_tc_eq, bind_ok]
        cases rrows with
        | Err e =>
          exact ⟨.Err e, by simp [core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame, core.convert.FromSame.from]⟩
        | Ok rows =>
          obtain ⟨_, _, _, hrc, _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
            compiled.public_statement.live_snapshot.next_pair_index lam hcan.1 hcan.2.1 hlam rows hrows
          obtain ⟨rh, hrh⟩ := build_copy_logup_helper_total platform (alloc.vec.Vec.deref rows)
            (by simpa [alloc.vec.Vec.deref] using hrows_len rows rfl)
            (by simpa [alloc.vec.Vec.deref] using hrc) chi hchi
          simp only [core.result.Result.Insts.CoreOpsTry.branch, hrh, bind_tc_eq, bind_ok]
          cases rh with
          | Ok hv => exact ⟨core.result.Result.Ok hv, by simp [core.result.Result.map_err]⟩
          | Err le =>
            refine ⟨core.result.Result.Err PoolV1PairTraceErrorV1.CopyImbalance, ?_⟩
            simp only [core.result.Result.map_err,
              aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure.Insts.CoreOpsFunctionFnOnceTupleLogUpErrorPoolV1PairTraceErrorV1,
              aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1.closure.Insts.CoreOpsFunctionFnOnceTupleLogUpErrorPoolV1PairTraceErrorV1.call_once,
              bind_tc_eq, bind_ok]
      obtain ⟨r1, hr1⟩ := hbh_total
      cases r1 with
      | Ok hv =>
        have hok : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
            ok (.Ok hv) := by
          rw [hcall_eq, hrnp]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, htrans, hr1,
            core.result.Result.map_err, bind_tc_eq, bind_ok]
        refine ⟨core.result.Result.Ok hv, hok, ?_, ?_⟩
        · intro hv' h; cases h; exact ⟨hr1, (helper_match _ hok).1 hv rfl⟩
        · intro _ h; cases h
      | Err e =>
        have hok : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
            ok (.Err r1_wire.Error.Public) := by
          rw [hcall_eq, hrnp]
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ↓reduceIte, htrans, hr1,
            core.result.Result.map_err,
            host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error,
            host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error.call_once,
            bind_tc_eq, bind_ok]
        refine ⟨core.result.Result.Err r1_wire.Error.Public, hok, ?_, ?_⟩
        · intro _ h; cases h
        · intro e' h; cases h; exact Or.inr ⟨rfl, (helper_match _ hok).2.2 rfl⟩

#print axioms host_semantic_no_pole_total
#print axioms pool_v1_pair_forest_copy_rows_v1_total
#print axioms build_copy_logup_helper_total
#print axioms closure_1_call_once_total

end PTOP.R2L.S57
end
