import PlatformWord
import R2LS57Stage6Helper
import R2LS57Columns
import CompilerRowHelperSum34b
import Pin3ConMaskCopyTotal

/-!
# Stage 6 Semantic Columns, Helper Sum & Mask Sum (`R2LS57Stage6Cols`)

Proves the Stage 6 column, helper-sum, and mask-sum theorems needed to step
`build_with_material` forward to `PTOP.R2L.S7.Stage7Entry`:
1. `StdOptionEqQM31Total` & `option_ne_some_zero_false`.
2. `semantic_columns_total` & `i3ColumnShape_of_stage5`.
3. `state_only_copy_helper_sum_total_s6` & `stage6_lane_sums_and_helper_sum_ok`.
4. `rows_mask_sum_total_ok` & `side_fold_total_ok`.
5. `stage6_mask_sum_eq_model` (matches `s57MaskSumOfHs` by definition).
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.S57

open Aeneas Aeneas.Std Aeneas.Std.WP Result ProverAspis
open aspis_statement.pool_v1.pair_tree_hiding aspis_statement.pool_v1.pair_forest_hiding
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_forest_semantic_oracle aspis_prover.state_only_hiding
open PVSim PVSim.Prelude PVSim.PreludeJoin
open PTOP.R2L PTOP.R2L.Glue PTOP.R2L.Model

/-! ## 1. `QM31.ZERO == QM31.ZERO` Helper -/

theorem qm31_zero_eq_zero_s6 :
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
      aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok true := by
  unfold aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
    aspis_core.field.CM31.Insts.CoreCmpPartialEqCM31.eq
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq
  simp [bind_tc_eq, bind_ok]

/-! ## 2. `host_semantic.semantic_columns` Totality & `I3.ColumnShape` Bridge -/

private theorem lift_m31_total_s6 (x : aspis_core.field.M31) :
    ∃ q, host_semantic.lift_m31 x = ok q := by
  unfold host_semantic.lift_m31 aspis_core.field.CM31.from_m31 aspis_core.field.QM31.from_cm31
  exact ⟨{ c0 := { a := x, b := aspis_core.field.M31.ZERO }, c1 := aspis_core.field.CM31.ZERO },
    by simp [bind_tc_eq, bind_ok]⟩

private theorem lift_column_total_s6 (platform : I1.PlatformWord64)
    (v : alloc.vec.Vec aspis_core.field.M31) (hlen : v.val.length = 1024) :
    ∃ out, host_semantic.lift_column v = ok out := by
  have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
  have hmax : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
  unfold host_semantic.lift_column
  have hsp :
      host_semantic.lift_column_loop v
        (alloc.vec.Vec.with_capacity aspis_core.field.QM31 (alloc.vec.Vec.len v)) 0#usize
        ⦃ _ => True ⦄ := by
    unfold host_semantic.lift_column_loop
    apply loop.spec_decr_nat
      (fun st : alloc.vec.Vec aspis_core.field.QM31 × Usize => 1024 - st.2.val)
      (fun st => st.2.val ≤ 1024 ∧ st.1.val.length ≤ st.2.val)
    · rintro ⟨out, j⟩ ⟨hj, hout⟩
      dsimp only at hj hout
      unfold host_semantic.lift_column_loop.body
      dsimp only
      by_cases hlt : j < alloc.vec.Vec.len v
      · have hlt_v : j.val < 1024 := by
          have : j.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        have hj_s : j.val < v.slice.val.length := by change j.val < v.val.length; omega
        obtain ⟨m, hm, _⟩ := slice_idx_ok v.slice j hj_s
        have hvm : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.M31)
            v j = ok m := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using hm
        obtain ⟨q, hq⟩ := lift_m31_total_s6 m
        have hcap : out.length < Usize.max := by
          have hlo : out.length = out.val.length := rfl; omega
        obtain ⟨out1, hout1, hout1_v⟩ := I2.spec_to_ok29 (alloc.vec.Vec.push_spec out q hcap)
        have hstep := usize_wrapping_add_1_s6 platform j (by omega)
        have hmod : (j.val + 1) % Usize.size = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hvm, hq, hout1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        have hlen1 : out1.val.length = out.val.length + 1 := by simp [hout1_v]
        exact ⟨by omega, by omega, by omega⟩
      · simp [hlt, spec_ok]
    · exact ⟨by simp, by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨out, hout, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨out, hout⟩

private theorem array_to_vec_qm31_total (a : Array aspis_core.field.QM31 1024#usize) :
    ∃ v, alloc.slice.Slice.to_vec aspis_core.field.QM31.Insts.CoreCloneClone (Array.to_slice a) = ok v := by
  obtain ⟨v, hv, _⟩ := I2.spec_to_ok29
    (alloc.slice.Slice.to_vec_spec aspis_core.field.QM31.Insts.CoreCloneClone (Array.to_slice a)
      (fun _ _ => rfl))
  exact ⟨v, hv⟩

/-- Unconditional totality of `host_semantic.semantic_columns` when each lane of `c1` has length 1024. -/
theorem semantic_columns_total (platform : I1.PlatformWord64)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hc1_len : ∀ i, i < 26 → (c1[i]!).val.length = 1024)
    (h1 g d : Array aspis_core.field.QM31 1024#usize) :
    ∃ cols : I3.QColumns, host_semantic.semantic_columns c1 h1 g d = ok cols := by
  have h26 : (26#usize).val = 26 := rfl
  have hc1_p : c1.val.length = 26 := by simpa [h26] using c1.property
  have hstep : ∀ (i : Usize), i.val < 26 →
      ∃ v out, Array.index_usize c1 i = ok v ∧ host_semantic.lift_column v = ok out := by
    intro i hi
    obtain ⟨v, hv, hvv⟩ := arr_idx_ok c1 i (by omega)
    have hveq : v = c1[i.val]! := by
      have h1 : c1[i.val]! = c1.val[i.val]! := Array.getElem!_Nat_eq c1 i.val
      rw [h1, getElem!_pos c1.val i.val (by omega), hvv]
    obtain ⟨out, hout⟩ := lift_column_total_s6 platform v (by rw [hveq]; exact hc1_len i.val hi)
    exact ⟨v, out, hv, hout⟩
  obtain ⟨v0, o0, hv0, ho0⟩ := hstep 0#usize (by decide)
  obtain ⟨v1, o1, hv1, ho1⟩ := hstep 1#usize (by decide)
  obtain ⟨v2, o2, hv2, ho2⟩ := hstep 2#usize (by decide)
  obtain ⟨v3, o3, hv3, ho3⟩ := hstep 3#usize (by decide)
  obtain ⟨v4, o4, hv4, ho4⟩ := hstep 4#usize (by decide)
  obtain ⟨v5, o5, hv5, ho5⟩ := hstep 5#usize (by decide)
  obtain ⟨v6, o6, hv6, ho6⟩ := hstep 6#usize (by decide)
  obtain ⟨v7, o7, hv7, ho7⟩ := hstep 7#usize (by decide)
  obtain ⟨v8, o8, hv8, ho8⟩ := hstep 8#usize (by decide)
  obtain ⟨v9, o9, hv9, ho9⟩ := hstep 9#usize (by decide)
  obtain ⟨v10, o10, hv10, ho10⟩ := hstep 10#usize (by decide)
  obtain ⟨v11, o11, hv11, ho11⟩ := hstep 11#usize (by decide)
  obtain ⟨v12, o12, hv12, ho12⟩ := hstep 12#usize (by decide)
  obtain ⟨v13, o13, hv13, ho13⟩ := hstep 13#usize (by decide)
  obtain ⟨v14, o14, hv14, ho14⟩ := hstep 14#usize (by decide)
  obtain ⟨v15, o15, hv15, ho15⟩ := hstep 15#usize (by decide)
  obtain ⟨v16, o16, hv16, ho16⟩ := hstep 16#usize (by decide)
  obtain ⟨v17, o17, hv17, ho17⟩ := hstep 17#usize (by decide)
  obtain ⟨v18, o18, hv18, ho18⟩ := hstep 18#usize (by decide)
  obtain ⟨v19, o19, hv19, ho19⟩ := hstep 19#usize (by decide)
  obtain ⟨v20, o20, hv20, ho20⟩ := hstep 20#usize (by decide)
  obtain ⟨v21, o21, hv21, ho21⟩ := hstep 21#usize (by decide)
  obtain ⟨v22, o22, hv22, ho22⟩ := hstep 22#usize (by decide)
  obtain ⟨v23, o23, hv23, ho23⟩ := hstep 23#usize (by decide)
  obtain ⟨v24, o24, hv24, ho24⟩ := hstep 24#usize (by decide)
  obtain ⟨v25, o25, hv25, ho25⟩ := hstep 25#usize (by decide)
  obtain ⟨o26, ho26⟩ := array_to_vec_qm31_total h1
  obtain ⟨o27, ho27⟩ := array_to_vec_qm31_total g
  obtain ⟨o28, ho28⟩ := array_to_vec_qm31_total d
  refine ⟨Array.make 29#usize [
      o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14,
      o15, o16, o17, o18, o19, o20, o21, o22, o23, o24, o25, o26, o27, o28], ?_⟩
  unfold host_semantic.semantic_columns
  simp only [hv0, ho0, hv1, ho1, hv2, ho2, hv3, ho3, hv4, ho4, hv5, ho5, hv6, ho6,
    hv7, ho7, hv8, ho8, hv9, ho9, hv10, ho10, hv11, ho11, hv12, ho12, hv13, ho13,
    hv14, ho14, hv15, ho15, hv16, ho16, hv17, ho17, hv18, ho18, hv19, ho19, hv20, ho20,
    hv21, ho21, hv22, ho22, hv23, ho23, hv24, ho24, hv25, ho25,
    ho26, ho27, ho28, lift, bind_tc_eq, bind_ok]

/-- Bridge from `Pin3Fold.ColumnShape` + full canonicality (from `R2LS57Columns.stage5_columns_all_29_eq`)
to `I3.ColumnShape`. -/
theorem i3ColumnShape_of_stage5 (_platform : I1.PlatformWord64) (cols : I3.QColumns)
    (hshape : Pin3Fold.ColumnShape cols)
    (hcanon : ∀ l, l < 29 → ∀ x ∈ (cols.val[l]!).val, Pin3Fold.CanonQM31 x) :
    I3.ColumnShape cols := by
  have h29 : (29#usize).val = 29 := rfl
  have hclen : cols.val.length = 29 := by simpa [h29] using cols.property
  intro v hv
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hv
  have hl29 : l < 29 := by omega
  have hget : cols.val[l] = cols.val[l]! := (getElem!_pos cols.val l hl).symm
  rw [hget]
  exact ⟨hshape l hl29, fun y hy => hcanon l hl29 y hy⟩

/-! ## 3. `state_only_copy_helper_sum` Totality & `LaneSums31` Zero Check -/

/-- Unconditional totality of `state_only_copy_helper_sum` on any 1024-element slice. -/
theorem state_only_copy_helper_sum_total_s6 (platform : I1.PlatformWord64)
    (h1 : Slice aspis_core.field.QM31) (hlen : h1.val.length = 1024) :
    ∃ o, aspis_statement.state_only_semantic.state_only_copy_helper_sum h1 = ok o := by
  have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
  obtain ⟨z, hz, hvz⟩ := I3.trace_rows34 platform
  have hlen_eq : Slice.len h1 = z := by
    apply UScalar.eq_of_val_eq
    rw [hvz]
    simpa [Slice.len] using hlen
  unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum
  simp only [hz, hlen_eq, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind_tc_eq, bind_ok]
  have hsp :
      aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
        z h1 aspis_core.field.QM31.ZERO 0#usize ⦃ _ => True ⦄ := by
    unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop
    apply loop.spec_decr_nat
      (fun st : aspis_core.field.QM31 × Usize => 1024 - st.2.val)
      (fun st => st.2.val ≤ 1024)
    · rintro ⟨s, row⟩ hrow
      dsimp only at hrow
      unfold aspis_statement.state_only_semantic.state_only_copy_helper_sum_loop.body
      dsimp only
      by_cases hlt : row < z
      · have hlt_v : row.val < 1024 := by
          have : row.val < z.val := hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨q, hq, _⟩ := slice_idx_ok h1 row (by omega)
        obtain ⟨s1, hs1⟩ := qm31_add_total_any s q
        have hstep := usize_wrapping_add_1_s6 platform row (by omega)
        have hmod : (row.val + 1) % Usize.size = row.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hq, hs1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        exact ⟨by omega, by omega⟩
      · simp [hlt, spec_ok]
    · simp
  obtain ⟨sum, hsum, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨some sum, by simp [hsum, bind_tc_eq, bind_ok]⟩

/-- Stage 6 `LaneSums31` and helper-sum check: for a real compiled payment whose helper succeeded
and passed padding, `LaneSums31 columns` holds, `state_only_copy_helper_sum = ok (some ZERO)`,
and the `!= some ZERO` guard evaluates to `ok false`. -/
theorem stage6_lane_sums_and_helper_sum_ok
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (sortRow : I3.StdSortUnstableU16Adopted16Nov)
    (dedupRow : I3.StdVecDedupU16Adopted16Nov)
    {payment : I3.Payment32} {compiled : I1.Compilation}
    (hcomp : I3.CompileReturn32 payment compiled)
    (lam chi : aspis_core.field.QM31)
    (hlam : PVQM31.CanonQM31 lam) (hchi : PVQM31.CanonQM31 chi)
    (hv : alloc.vec.Vec aspis_core.field.QM31)
    (hhelp : aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
      compiled.trace compiled.public_statement.live_snapshot.next_pair_index lam chi = ok (.Ok hv))
    (s4 : Slice aspis_core.field.QM31) (hs4 : s4.val = hv.val)
    (h1p : Array aspis_core.field.QM31 1024#usize)
    (h1p_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1p.val[r]!)
    (s6 : Slice aspis_core.field.QM31)
    (hap : apply_pool_v1_pair_forest_h1_padding_mask_v1 s4 (Array.to_slice h1p) = ok (.Ok (), s6))
    (h1 : Array aspis_core.field.QM31 1024#usize) (hh1 : h1.val = s6.val)
    (h1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (g d : Array aspis_core.field.QM31 1024#usize)
    (cols : I3.QColumns)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok cols) :
    I3.LaneSums31 cols ∧
    aspis_statement.state_only_semantic.state_only_copy_helper_sum (Array.to_slice h1) =
      ok (some aspis_core.field.QM31.ZERO) ∧
    aspis_core.field.QM31.Insts.CoreCmpPartialEqQM31.eq
      aspis_core.field.QM31.ZERO aspis_core.field.QM31.ZERO = ok true := by
  have h1024 : (1024#usize).val = 1024 := rfl
  have hbind : I3.CallerBound27 (I3.publicOf32 payment compiled) compiled :=
    I3.callerbound32 payment compiled hcomp
  have hcan : I1.CanonicalCompilation compiled := by
    rcases hbind with ⟨p, w, ctx, s, t, he, _⟩ | ⟨p, w, ctx, s, t, he, _⟩
    · exact (I1.i1_target platform).1 p w ctx s compiled he
    · exact (I1.i1_target platform).2 p w ctx s compiled he
  have hvals : ∀ rows : alloc.vec.Vec aspis_statement.logup.CopyLogUpRow,
      pool_v1_pair_forest_copy_rows_v1 compiled.trace
        compiled.public_statement.live_snapshot.next_pair_index lam = ok (.Ok rows) →
      ∀ r ∈ rows.val, I3.RowValuesCanon r := by
    intro rows hrows
    obtain ⟨_, _, _, hv', _⟩ := I3.copy_rows_vals25 platform 0 compiled.trace
      compiled.public_statement.live_snapshot.next_pair_index lam hcan.1 hcan.2.1 hlam rows hrows
    exact hv'
  obtain ⟨rows, R, hrows', hR, _, _, _⟩ :=
    I3.copy_helper_v1_rows platform compiled.trace
      compiled.public_statement.live_snapshot.next_pair_index lam chi hchi hv hhelp hvals
  have hpaired : I2.RegistryPaired compiled := by
    have hI2 := I2.i2_target_on_registry_success12 contents R hR platform
    rcases hbind with ⟨p, w, ctx, s, t, he, _⟩ | ⟨p, w, ctx, s, t, he, _⟩
    · exact hI2.1 p w ctx s compiled he
    · exact hI2.2 p w ctx s compiled he
  have hsum := I3.helper_sum_zero25_of_paired platform compiled hcan hpaired lam chi hlam hchi hv hhelp
  have hlane : I3.LaneSums31 cols :=
    I3.lane_sums31 platform contents sortRow dedupRow compiled.trace
      compiled.public_statement.live_snapshot.next_pair_index lam chi hchi hv hhelp hvals hsum.2
      s4 (Array.to_slice h1p) s6 hs4 hap
      (fun r hr => by simpa [Array.to_slice] using h1p_canon r hr)
      c1 h1 g d hh1 cols hsem
  have hh1_len : (Array.to_slice h1).val.length = 1024 := by
    have : h1.val.length = 1024 := by simpa [h1024] using h1.property
    simpa [Array.to_slice] using this
  obtain ⟨o, ho⟩ := state_only_copy_helper_sum_total_s6 platform (Array.to_slice h1) hh1_len
  have ho_eq : o = some aspis_core.field.QM31.ZERO :=
    I3.helper_sum_reached34 platform c1 h1 g d cols hsem hlane h1_canon o ho
  rw [ho_eq] at ho
  exact ⟨hlane, ho, qm31_zero_eq_zero_s6⟩

/-! ## 4. `rows_mask_sum` and `side_fold` Totality -/

private theorem row_mask_value_total_s6 (platform : I1.PlatformWord64)
    (cols : I3.QColumns) (hcols : I3.ColumnShape cols)
    (row : Usize) (hrow : row.val < 1024) :
    ∃ q, host_semantic.row_mask_value cols row = ok q := by
  have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
  have h10 : (10#usize).val = 10 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have h29 : (29#usize).val = 29 := rfl
  have hclen : cols.val.length = 29 := by simpa [h29] using cols.property
  have hlane_len : ∀ l : Usize, l.val < 29 →
      ∃ v, Array.index_usize cols l = ok v ∧ v.val.length = 1024 := by
    intro l hl
    obtain ⟨v, hv, hvv⟩ := arr_idx_ok cols l (by omega)
    have hmem : v ∈ cols.val := by rw [hvv]; exact List.getElem_mem (by omega)
    exact ⟨v, hv, (hcols v hmem).1⟩
  unfold host_semantic.row_mask_value
  -- Loop 0: build point : Array QM31 10
  have hsp0 : host_semantic.row_mask_value_loop0 row
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) 0#usize 10#u32 ⦃ _ => True ⦄ := by
    unfold host_semantic.row_mask_value_loop0
    apply loop.spec_decr_nat
      (fun st : Array aspis_core.field.QM31 10#usize × Usize × U32 => 10 - st.2.1.val)
      (fun st => st.2.1.val ≤ 10)
    · rintro ⟨pt, i, sh⟩ hi
      dsimp only at hi
      unfold host_semantic.row_mask_value_loop0.body
      dsimp only
      by_cases hlt : i < 10#usize
      · have hlt_v : i.val < 10 := by change i.val < (10#usize).val at hlt; omega
        have hplen : pt.val.length = 10 := by simpa [h10] using pt.property
        simp only [hlt, ↓reduceIte, lift, bind_tc_eq, bind_ok]
        have hstep := usize_wrapping_add_1_s6 platform i (by omega)
        have hmod : (i.val + 1) % Usize.size = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        split_ifs
        · obtain ⟨pt1, hpt1, _⟩ := arr_upd_ok pt i aspis_core.field.QM31.ONE (by omega)
          simp [hpt1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
          exact ⟨by omega, by omega⟩
        · simp [lift, bind_tc_eq, bind_ok, spec_ok, hmod]
          exact ⟨by omega, by omega⟩
      · simp [hlt, spec_ok]
    · simp
  obtain ⟨pt1, hpt1, _⟩ := I2.spec_to_ok29 hsp0
  -- Loop 1: build c1 : Array QM31 16
  have hsp1 : host_semantic.row_mask_value_loop1 cols row
      (Array.repeat 16#usize aspis_core.field.QM31.ZERO) 0#usize ⦃ _ => True ⦄ := by
    unfold host_semantic.row_mask_value_loop1
    apply loop.spec_decr_nat
      (fun st : Array aspis_core.field.QM31 16#usize × Usize => 16 - st.2.val)
      (fun st => st.2.val ≤ 16)
    · rintro ⟨c1a, i⟩ hi
      dsimp only at hi
      unfold host_semantic.row_mask_value_loop1.body
      dsimp only
      by_cases hlt : i < 16#usize
      · have hlt_v : i.val < 16 := by change i.val < (16#usize).val at hlt; omega
        have hcl : c1a.val.length = 16 := by simpa [h16] using c1a.property
        simp only [hlt, ↓reduceIte]
        obtain ⟨v, hv, hvlen⟩ := hlane_len i (by omega)
        have hrow_s : row.val < v.slice.val.length := by change row.val < v.val.length; omega
        obtain ⟨q, hq, _⟩ := slice_idx_ok v.slice row hrow_s
        have hvq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
            v row = ok q := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using hq
        obtain ⟨a1, ha1, _⟩ := arr_upd_ok c1a i q (by omega)
        have hstep := usize_wrapping_add_1_s6 platform i (by omega)
        have hmod : (i.val + 1) % Usize.size = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hv]; simp only [bind_tc_eq, bind_ok]
        rw [hvq]; simp [ha1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        exact ⟨by omega, by omega⟩
      · simp [hlt, spec_ok]
    · simp
  obtain ⟨c11, hc11, _⟩ := I2.spec_to_ok29 hsp1
  -- Loop 2: build mask_only : Array QM31 10
  have hsp2 : host_semantic.row_mask_value_loop2 cols row
      (Array.repeat 10#usize aspis_core.field.QM31.ZERO) 0#usize ⦃ _ => True ⦄ := by
    unfold host_semantic.row_mask_value_loop2
    apply loop.spec_decr_nat
      (fun st : Array aspis_core.field.QM31 10#usize × Usize => 10 - st.2.val)
      (fun st => st.2.val ≤ 10)
    · rintro ⟨mo, i⟩ hi
      dsimp only at hi
      unfold host_semantic.row_mask_value_loop2.body
      dsimp only
      by_cases hlt : i < 10#usize
      · have hlt_v : i.val < 10 := by change i.val < (10#usize).val at hlt; omega
        have hml : mo.val.length = 10 := by simpa [h10] using mo.property
        simp only [hlt, ↓reduceIte, lift, bind_tc_eq, bind_ok]
        have hadd16 : (Std.Usize.wrapping_add 16#usize i).val = 16 + i.val := by
          simpa [h16] using PlatformWord.usize_wrapping_add_val 16#usize i (by rw [h16]; omega)
        obtain ⟨v, hv, hvlen⟩ := hlane_len (Std.Usize.wrapping_add 16#usize i) (by omega)
        have hrow_s : row.val < v.slice.val.length := by change row.val < v.val.length; omega
        obtain ⟨q, hq, _⟩ := slice_idx_ok v.slice row hrow_s
        have hvq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
            v row = ok q := by
          simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
            core.slice.index.Usize.index, alloc.vec.Vec.deref] using hq
        obtain ⟨a1, ha1, _⟩ := arr_upd_ok mo i q (by omega)
        have hstep := usize_wrapping_add_1_s6 platform i (by omega)
        have hmod : (i.val + 1) % Usize.size = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hv]; simp only [bind_tc_eq, bind_ok]
        rw [hvq]; simp [ha1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        exact ⟨by omega, by omega⟩
      · simp [hlt, spec_ok]
    · simp
  obtain ⟨mo1, hmo1, _⟩ := I2.spec_to_ok29 hsp2
  -- Lane 27 (explicit_g) + state_only_selected_mask_value_total
  have h27 : (27#usize).val = 27 := rfl
  obtain ⟨v27, hv27, hv27len⟩ := hlane_len 27#usize (by omega)
  have hrow_27 : row.val < v27.slice.val.length := by change row.val < v27.val.length; omega
  obtain ⟨q27, hq27, _⟩ := slice_idx_ok v27.slice row hrow_27
  have hvq27 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice aspis_core.field.QM31)
      v27 row = ok q27 := by
    simpa [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice,
      core.slice.index.Usize.index, alloc.vec.Vec.deref] using hq27
  obtain ⟨out, hout⟩ := Pin3Con.state_only_selected_mask_value_total c11 mo1 q27 pt1
  exact ⟨out, by simp only [hpt1, hc11, hmo1, hv27, hvq27, hout, bind_tc_eq, bind_ok]⟩

/-- Unconditional totality of `host_semantic.rows_mask_sum` on any `I3.ColumnShape` columns. -/
theorem rows_mask_sum_total_ok (platform : I1.PlatformWord64)
    (cols : I3.QColumns) (hcols : I3.ColumnShape cols) :
    ∃ total, host_semantic.rows_mask_sum cols = ok total := by
  have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
  have h1024 : (1024#usize).val = 1024 := rfl
  unfold host_semantic.rows_mask_sum
  have hsp :
      host_semantic.rows_mask_sum_loop cols aspis_core.field.QM31.ZERO 0#usize ⦃ _ => True ⦄ := by
    unfold host_semantic.rows_mask_sum_loop
    apply loop.spec_decr_nat
      (fun st : aspis_core.field.QM31 × Usize => 1024 - st.2.val)
      (fun st => st.2.val ≤ 1024)
    · rintro ⟨ms, row⟩ hrow
      dsimp only at hrow
      unfold host_semantic.rows_mask_sum_loop.body
      dsimp only
      by_cases hlt : row < 1024#usize
      · have hlt_v : row.val < 1024 := by change row.val < (1024#usize).val at hlt; omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨q, hq⟩ := row_mask_value_total_s6 platform cols hcols row hlt_v
        obtain ⟨ms1, hms1⟩ := qm31_add_total_any ms q
        have hstep := usize_wrapping_add_1_s6 platform row (by omega)
        have hmod : (row.val + 1) % Usize.size = row.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hq, hms1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        exact ⟨by omega, by omega⟩
      · simp [hlt, spec_ok]
    · simp
  obtain ⟨total, htotal, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨total, htotal⟩

/-- Unconditional totality of `host_semantic.side_fold dc side` for `side < 2`. -/
theorem side_fold_total_ok (platform : I1.PlatformWord64)
    (dc : Array aspis_core.field.QM31 1024#usize) (side : Usize) (hside : side.val < 2) :
    ∃ q, host_semantic.side_fold dc side = ok q := by
  have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
  have h1024 : (1024#usize).val = 1024 := rfl
  have h28 : (28#usize).val = 28 := rfl
  have hdclen : dc.val.length = 1024 := by simpa [h1024] using dc.property
  have hi_v : (Std.Usize.wrapping_mul 28#usize side).val = 28 * side.val := by
    simpa [h28] using PlatformWord.usize_wrapping_mul_val 28#usize side (by rw [h28]; omega)
  have hi1_v : (Std.Usize.wrapping_add side 1#usize).val = side.val + 1 :=
    usize_wrapping_add_1_s6 platform side (by omega)
  have hi2_v : (Std.Usize.wrapping_mul 28#usize (Std.Usize.wrapping_add side 1#usize)).val =
      28 * (side.val + 1) := by
    simpa [h28, hi1_v] using
      PlatformWord.usize_wrapping_mul_val 28#usize (Std.Usize.wrapping_add side 1#usize)
        (by rw [h28, hi1_v]; omega)
  unfold host_semantic.side_fold
  simp only [lift, bind_tc_eq, bind_ok]
  let i := Std.Usize.wrapping_mul 28#usize side
  let i2 := Std.Usize.wrapping_mul 28#usize (Std.Usize.wrapping_add side 1#usize)
  have hi_eq : i.val = 28 * side.val := hi_v
  have hi2_eq : i2.val = 28 * (side.val + 1) := hi2_v
  have hsl_len : (Array.to_slice dc).length = 1024 := by
    have : (Array.to_slice dc).val.length = 1024 := by simpa [Array.to_slice] using hdclen
    exact this
  have hsub : ∃ h : Slice aspis_core.field.QM31,
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeUsizeSlice aspis_core.field.QM31)) dc
        { start := i, «end» := i2 } = ok h ∧ h.val.length = 28 := by
    have hcond : i ≤ i2 ∧ i2.val ≤ (Array.to_slice dc).length := by
      refine ⟨?_, ?_⟩
      · show i.val ≤ i2.val; omega
      · omega
    simp only [core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice,
      core.slice.index.SliceIndexRangeUsizeSlice.index,
      hcond, and_self, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp [List.slice, hdclen, hi_eq, hi2_eq]
    omega
  obtain ⟨h, hh, hhlen⟩ := hsub
  rw [hh]
  simp only [bind_tc_eq, bind_ok]
  obtain ⟨q0, hq0, _⟩ := slice_idx_ok h 0#usize (by rw [hhlen]; decide)
  rw [hq0]
  simp only [bind_tc_eq, bind_ok]
  unfold host_semantic.add_all
  have hsp : host_semantic.add_all_loop h q0 0#usize ⦃ _ => True ⦄ := by
    unfold host_semantic.add_all_loop
    apply loop.spec_decr_nat
      (fun st : aspis_core.field.QM31 × Usize => 28 - st.2.val)
      (fun st => st.2.val ≤ 28)
    · rintro ⟨acc, j⟩ hj
      dsimp only at hj
      unfold host_semantic.add_all_loop.body
      dsimp only
      by_cases hlt : j < Slice.len h
      · have hlt_v : j.val < 28 := by
          have : j.val < h.val.length := by simpa [Slice.len] using hlt
          omega
        simp only [hlt, ↓reduceIte]
        obtain ⟨q, hq, _⟩ := slice_idx_ok h j (by omega)
        obtain ⟨acc1, hacc1⟩ := qm31_add_total_any acc q
        have hstep := usize_wrapping_add_1_s6 platform j (by omega)
        have hmod : (j.val + 1) % Usize.size = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp [hq, hacc1, lift, bind_tc_eq, bind_ok, spec_ok, hmod]
        exact ⟨by omega, by omega⟩
      · simp [hlt, spec_ok]
    · simp
  obtain ⟨res, hres, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨res, hres⟩

/-- Stage 6 mask-sum value matches the pure model callback `s57MaskSumOfHs`. -/
theorem stage6_mask_sum_eq_model
    (_platform : I1.PlatformWord64)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (hfrom : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
        oracleDigest realBackendCommitments) (noised, mask_only) = ok c1)
    (h1 g d : Array aspis_core.field.QM31 1024#usize)
    (hh1_canon : ∀ r, r < 1024 → PVQM31.CanonQM31 h1.val[r]!)
    (cols : I3.QColumns)
    (hsem : host_semantic.semantic_columns c1 h1 g d = ok cols)
    (dc : Array aspis_core.field.QM31 1024#usize)
    (hdc : transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d = ok dc)
    (total q0 q1 s1 q2 q3 mask_sum2 : aspis_core.field.QM31)
    (htotal : host_semantic.rows_mask_sum cols = ok total)
    (hf0 : host_semantic.side_fold dc 0#usize = ok q0)
    (hm0 : aspis_core.field.QM31.mul_m31 q0 512#u32 = ok q1)
    (ha0 : aspis_core.field.QM31.add total q1 = ok s1)
    (hf1 : host_semantic.side_fold dc 1#usize = ok q2)
    (hm1 : aspis_core.field.QM31.mul_m31 q2 512#u32 = ok q3)
    (ha1 : aspis_core.field.QM31.add s1 q3 = ok mask_sum2) :
    qm31ToQ4 mask_sum2 = s57MaskSumOfHs noised mask_only d g (qm31ListToQ4 h1.val) := by
  have hh1_canon' : ∀ r, r < 1024 →
      PVQM31.CanonQM31 (@getElem! (List aspis_core.field.QM31) Nat aspis_core.field.QM31
        (fun l i => i < l.length) List.instGetElem?NatLtLength
        instInhabitedQM31_r2LS57ModelDef h1.val r) := by
    intro r hr
    have h1024 : (1024#usize).val = 1024 := rfl
    have hlen : h1.val.length = 1024 := by simpa [h1024] using h1.property
    have hc := hh1_canon r hr
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < h1.val.length),
      Option.getD_some] at hc ⊢
    exact hc
  unfold s57MaskSumOfHs
  rw [q4ListToArray1024_qm31ListToQ4 hh1_canon']
  have hcomp_eq :
      (do
        let c1_0 ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised, mask_only)
        let columns ← host_semantic.semantic_columns c1_0 h1 g d
        let dc_0 ← transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d
        let mask_sum ← host_semantic.rows_mask_sum columns
        let q ← host_semantic.side_fold dc_0 0#usize
        let q1_0 ← aspis_core.field.QM31.mul_m31 q 512#u32
        let mask_sum1 ← aspis_core.field.QM31.add mask_sum q1_0
        let q2_0 ← host_semantic.side_fold dc_0 1#usize
        let q3_0 ← aspis_core.field.QM31.mul_m31 q2_0 512#u32
        aspis_core.field.QM31.add mask_sum1 q3_0) = ok mask_sum2 := by
    simp only [hfrom, hsem, hdc, htotal, hf0, hm0, ha0, hf1, hm1, ha1, bind_tc_eq, bind_ok]
  have hex : ∃ q,
      (do
        let c1_0 ← core.array.from_fn 26#usize
          (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31
            oracleDigest realBackendCommitments) (noised, mask_only)
        let columns ← host_semantic.semantic_columns c1_0 h1 g d
        let dc_0 ← transport.Variant.coefficients aspis_core.field.QM31.Insts.CoreMarkerCopy .S2 d
        let mask_sum ← host_semantic.rows_mask_sum columns
        let q ← host_semantic.side_fold dc_0 0#usize
        let q1_0 ← aspis_core.field.QM31.mul_m31 q 512#u32
        let mask_sum1 ← aspis_core.field.QM31.add mask_sum q1_0
        let q2_0 ← host_semantic.side_fold dc_0 1#usize
        let q3_0 ← aspis_core.field.QM31.mul_m31 q2_0 512#u32
        aspis_core.field.QM31.add mask_sum1 q3_0) = ok q := ⟨mask_sum2, hcomp_eq⟩
  dsimp only
  rw [dif_pos hex]
  have hch := Classical.choose_spec hex
  have heq := Result.ok_injective (hch.symm.trans hcomp_eq)
  rw [heq]

#print axioms semantic_columns_total
#print axioms i3ColumnShape_of_stage5
#print axioms state_only_copy_helper_sum_total_s6
#print axioms stage6_lane_sums_and_helper_sum_ok
#print axioms rows_mask_sum_total_ok
#print axioms side_fold_total_ok
#print axioms stage6_mask_sum_eq_model

end PTOP.R2L.S57
end
