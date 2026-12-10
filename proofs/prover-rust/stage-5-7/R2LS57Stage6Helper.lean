import PlatformWord
import R2LS57Stage6Reg
import CompilerRowCopyRegistry25
import CompilerRowCopyVals25
import ClientQM31InverseRefine

/-!
# Stage 6 Helper Closure Totality (`R2LS57Stage6Helper`)

Proves deterministic totality and exact `s57HelperExact` branch alignment for the muted-copy /
total-helper pin:
- `pool_v1_pair_forest_copy_rows_v1` (`pool_v1_pair_forest_copy_rows_v1_total`)
- `aspis_statement.logup.build_copy_logup_helper_total` (`build_copy_logup_helper_total`)
- `host_semantic.build_with_material.closure_1.call_once` (`closure_1_call_once_total`)

Note: the former theorem `host_semantic_no_pole_total` is retired because
`host_semantic.no_pole` is no longer called by `closure_1` and is omitted by Charon reachability.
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

/-! ## 1. `pool_v1_pair_forest_copy_rows_v1`, `build_copy_logup_helper_total`, and `closure_1.call_once` Totality -/

private theorem from_elem_total_s6 {T : Type} (inst : core.clone.Clone T)
    (hclone : ∀ x : T, inst.clone x = ok x) (x : T) (n : Usize) :
    ∃ v : alloc.vec.Vec T, alloc.vec.from_elem inst x n = ok v ∧ v.val.length = n.val := by
  obtain ⟨v, hv, hrep⟩ := I2.spec_to_ok29 (alloc.vec.from_elem_spec inst x n (hclone x))
  exact ⟨v, hv, by rw [hrep.1]; simp⟩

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

private theorem copy_logup_helper_term_total_ok
    (chi endpoint : aspis_core.field.QM31)
    (hchi : PVQM31.CanonQM31 chi) (hend : PVQM31.CanonQM31 endpoint)
    (weight : aspis_core.field.M31) :
    ∃ r, aspis_statement.logup.copy_logup_helper_term_total chi endpoint weight = ok r := by
  unfold aspis_statement.logup.copy_logup_helper_term_total
  obtain ⟨q, hq, cq, _⟩ := PVQM31.qm31_sub_refines chi endpoint hchi hend
  rw [hq]
  simp only [bind_tc_eq, bind_ok]
  by_cases hz : PVQM31.absQM31 q = 0
  · rw [PVQM31.qm31_try_inv_abs_zero_none q cq hz]
    exact ⟨aspis_core.field.QM31.ZERO, by simp only [bind_tc_eq, bind_ok]⟩
  · obtain ⟨inv, hinv, _, _⟩ := PVQM31.qm31_try_inv_refines q cq hz
    rw [hinv]
    simp only [bind_tc_eq, bind_ok]
    exact qm31_mul_m31_total_any inv weight

private theorem copy_logup_helper_row_total_ok (_platform : I1.PlatformWord64)
    (row : aspis_statement.logup.CopyLogUpRow) (hrc : I3.RowValuesCanon row)
    (chi : aspis_core.field.QM31) (hchi : PVQM31.CanonQM31 chi) :
    ∃ r, aspis_statement.logup.copy_logup_helper_row_total row chi = ok r := by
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
  obtain ⟨tp0, htp0⟩ := copy_logup_helper_term_total_ok chi pv0 hchi (hrc.1 pv0 hpv0m) pw0
  obtain ⟨tp1, htp1⟩ := copy_logup_helper_term_total_ok chi pv1 hchi (hrc.1 pv1 hpv1m) pw1
  obtain ⟨tc0, htc0⟩ := copy_logup_helper_term_total_ok chi cv0 hchi (hrc.2 cv0 hcv0m) cw0
  obtain ⟨tc1, htc1⟩ := copy_logup_helper_term_total_ok chi cv1 hchi (hrc.2 cv1 hcv1m) cw1
  have hstep0 : ∃ v0,
      (if bp0 then do
        let q ← Array.index_usize row.producer_values 0#usize
        let q1 ← aspis_statement.logup.copy_logup_helper_term_total chi q pw0
        aspis_core.field.QM31.add aspis_core.field.QM31.ZERO q1
      else ok aspis_core.field.QM31.ZERO) = ok v0 := by
    cases bp0
    · exact ⟨aspis_core.field.QM31.ZERO, rfl⟩
    · obtain ⟨v0, hv0⟩ := qm31_add_total_any aspis_core.field.QM31.ZERO tp0
      exact ⟨v0, by simp only [↓reduceIte, hpv0, htp0, hv0, bind_tc_eq, bind_ok]⟩
  obtain ⟨v0, hv0⟩ := hstep0
  have hstep1 : ∃ v1,
      (if bp1 then do
        let q ← Array.index_usize row.producer_values 1#usize
        let q1 ← aspis_statement.logup.copy_logup_helper_term_total chi q pw1
        aspis_core.field.QM31.add v0 q1
      else ok v0) = ok v1 := by
    cases bp1
    · exact ⟨v0, rfl⟩
    · obtain ⟨v1, hv1⟩ := qm31_add_total_any v0 tp1
      exact ⟨v1, by simp only [↓reduceIte, hpv1, htp1, hv1, bind_tc_eq, bind_ok]⟩
  obtain ⟨v1, hv1⟩ := hstep1
  have hstep2 : ∃ v2,
      (if bc0 then do
        let q ← Array.index_usize row.consumer_values 0#usize
        let q1 ← aspis_statement.logup.copy_logup_helper_term_total chi q cw0
        aspis_core.field.QM31.sub v1 q1
      else ok v1) = ok v2 := by
    cases bc0
    · exact ⟨v1, rfl⟩
    · obtain ⟨v2, hv2⟩ := qm31_sub_total_any v1 tc0
      exact ⟨v2, by simp only [↓reduceIte, hcv0, htc0, hv2, bind_tc_eq, bind_ok]⟩
  obtain ⟨v2, hv2⟩ := hstep2
  have hstep3 : ∃ v3,
      (if bc1 then do
        let q ← Array.index_usize row.consumer_values 1#usize
        let q1 ← aspis_statement.logup.copy_logup_helper_term_total chi q cw1
        aspis_core.field.QM31.sub v2 q1
      else ok v2) = ok v3 := by
    cases bc1
    · exact ⟨v2, rfl⟩
    · obtain ⟨v3, hv3⟩ := qm31_sub_total_any v2 tc1
      exact ⟨v3, by simp only [↓reduceIte, hcv1, htc1, hv3, bind_tc_eq, bind_ok]⟩
  obtain ⟨v3, hv3⟩ := hstep3
  refine ⟨v3, ?_⟩
  unfold aspis_statement.logup.copy_logup_helper_row_total
  simp only [hpw0, hbp0, hv0, hpw1, hbp1, hv1, hcw0, hbc0, hv2, hcw1, hbc1, hv3, bind_tc_eq, bind_ok]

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

/-- Totality of `aspis_statement.logup.build_copy_logup_helper_total` on canonical copy rows. -/
theorem build_copy_logup_helper_total (platform : I1.PlatformWord64)
    (rows : Slice aspis_statement.logup.CopyLogUpRow)
    (hlen : rows.val.length = 1024)
    (hrc : ∀ r ∈ rows.val, I3.RowValuesCanon r)
    (chi : aspis_core.field.QM31) (hchi : PVQM31.CanonQM31 chi) :
    ∃ hv, aspis_statement.logup.build_copy_logup_helper_total rows chi = ok hv := by
  unfold aspis_statement.logup.build_copy_logup_helper_total
  have hsp :
      aspis_statement.logup.build_copy_logup_helper_total_loop
        { start := 0#usize, «end» := Slice.len rows } rows chi
        (alloc.vec.Vec.with_capacity aspis_core.field.QM31 (Slice.len rows)) ⦃ _ => True ⦄ := by
    unfold aspis_statement.logup.build_copy_logup_helper_total_loop
    apply loop.spec_decr_nat
      (fun st : core.ops.range.Range Usize × alloc.vec.Vec aspis_core.field.QM31 =>
        1024 - st.1.start.val)
      (fun st => st.1.«end».val = 1024 ∧ st.1.start.val ≤ 1024 ∧ st.2.val.length ≤ st.1.start.val)
    · rintro ⟨iter, helper⟩ ⟨hend, hstart, hhl⟩
      dsimp only at hend hstart hhl
      unfold aspis_statement.logup.build_copy_logup_helper_total_loop.body
      dsimp only
      by_cases hlt : iter.start < iter.«end»
      · have hlt_v : iter.start.val < 1024 := by
          have : iter.start.val < iter.«end».val := hlt; omega
        rw [range_usize_next_lt platform iter hend hlt]
        simp only [bind_tc_eq, bind_ok]
        obtain ⟨row, hrow, hrow_v⟩ := slice_idx_ok rows iter.start (by omega)
        have hrow_mem : row ∈ rows.val := by rw [hrow_v]; exact List.getElem_mem (by omega)
        obtain ⟨val, hr⟩ := copy_logup_helper_row_total_ok platform row (hrc row hrow_mem) chi hchi
        have hcap : helper.length < Usize.max := by
          have hmax' : 2 ^ 32 - 1 ≤ Usize.max := PlatformWord.usize_max_ge
          have hlen_h : helper.length = helper.val.length := rfl
          omega
        obtain ⟨helper1, hh1, hh1_v⟩ := I2.spec_to_ok29
          (alloc.vec.Vec.push_spec helper val hcap)
        have hsz : 2 ^ 32 ≤ Usize.size := PlatformWord.usize_size_ge
        have hmod : (iter.start.val + 1) % Usize.size = iter.start.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        simp [hrow, hr, hh1, bind_tc_eq, bind_ok, spec_ok, hmod]
        have hlen1 : helper1.val.length = helper.val.length + 1 := by simp [hh1_v]
        exact ⟨hend, by omega, by omega, by omega⟩
      · rw [range_usize_next_ge iter hlt]
        simp [bind_tc_eq, bind_ok, spec_ok]
    · exact ⟨by simpa [Slice.len] using hlen, by simp, by simp [alloc.vec.Vec.with_capacity]⟩
  obtain ⟨helper1, hloop, _⟩ := I2.spec_to_ok29 hsp
  exact ⟨helper1, by simpa only [bind_tc_eq, bind_ok] using hloop⟩

/-- Complete totality and `s57HelperExact` branch-matching theorem for Stage 6's emitted
`host_semantic.build_with_material.closure_1.call_once`. Under the total-helper pin,
`closure_1` never returns `Error.ActivePole`. -/
theorem closure_1_call_once_total
    (platform : I1.PlatformWord64)
    (contents : I2.StdVecTryReserveExactContents)
    (reserve72 : I2.StdVecTryReserveExactRows72Success)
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
        e = r1_wire.Error.Public ∧
          s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .error .publicError) := by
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
  have hcall_eq :
      fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
        (do
          let pvplpsv ←
            aspis_statement.pool_v1.pair_forest_semantic_terminal.r0.Public.transition
              (I3.publicOf32 payment compiled)
          let r1 ←
            aspis_statement.pool_v1.pair_forest_semantic_oracle.build_pool_v1_pair_forest_copy_helper_v1
              compiled.trace pvplpsv.live_snapshot.next_pair_index lam chi
          core.result.Result.map_err
            (host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error
              oracleDigest realBackendCommitments) r1 ()) := rfl
  have helper_match : ∀ res,
      fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) = ok res →
      (∀ hv, res = .Ok hv →
        s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .ok (qm31ListToQ4 hv.val)) ∧
      (res = .Err r1_wire.Error.Public →
        s57HelperExact payment compiled (qm31ToQ4 lam) (qm31ToQ4 chi) = .error .publicError) := by
    intro res hres
    have hres' :
        (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) = ok res := by
      rw [hq_lam, hq_chi]; exact hres
    refine ⟨?_, ?_⟩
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
      have hnap : (host_semantic.build_with_material.closure_1.Insts.CoreOpsFunctionFnOncePairQM31QM31ResultVecQM31Error
          oracleDigest realBackendCommitments).call_once
          (compiled, I3.publicOf32 payment compiled)
          (q4ToQM31 (qm31ToQ4 lam), q4ToQM31 (qm31ToQ4 chi)) ≠ ok (.Err r1_wire.Error.ActivePole) := by
        intro h
        have := Result.ok_injective (h.symm.trans hres'); cases this
      dsimp only
      rw [dif_neg hnex, if_neg hnap]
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
      obtain ⟨hv, hhv⟩ := build_copy_logup_helper_total platform (alloc.vec.Vec.deref rows)
        (by simpa [alloc.vec.Vec.deref] using hrows_len rows rfl)
        (by simpa [alloc.vec.Vec.deref] using hrc) chi hchi
      exact ⟨core.result.Result.Ok hv, by
        simp only [core.result.Result.Insts.CoreOpsTry.branch, hhv, bind_tc_eq, bind_ok]⟩
  obtain ⟨r1, hr1⟩ := hbh_total
  cases r1 with
  | Ok hv =>
    have hok : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
        ok (.Ok hv) := by
      rw [hcall_eq]
      simp only [htrans, hr1, core.result.Result.map_err, bind_tc_eq, bind_ok]
    refine ⟨core.result.Result.Ok hv, hok, ?_, ?_⟩
    · intro hv' h; cases h; exact ⟨hr1, (helper_match _ hok).1 hv rfl⟩
    · intro _ h; cases h
  | Err e =>
    have hok : fnOnceInst.call_once (compiled, I3.publicOf32 payment compiled) (lam, chi) =
        ok (.Err r1_wire.Error.Public) := by
      rw [hcall_eq]
      simp only [htrans, hr1, core.result.Result.map_err,
        host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error,
        host_semantic.build_with_material.closure_1.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairTraceErrorV1Error.call_once,
        bind_tc_eq, bind_ok]
    refine ⟨core.result.Result.Err r1_wire.Error.Public, hok, ?_, ?_⟩
    · intro _ h; cases h
    · intro e' h; cases h; exact ⟨rfl, (helper_match _ hok).2 rfl⟩

#print axioms pool_v1_pair_forest_copy_rows_v1_total
#print axioms build_copy_logup_helper_total
#print axioms closure_1_call_once_total

end PTOP.R2L.S57
end
