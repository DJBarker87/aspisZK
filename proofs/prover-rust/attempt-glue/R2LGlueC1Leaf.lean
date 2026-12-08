import R2LGlueC1Encode
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.R2L.S57 PTOP.Satisfier PTOP.Satisfier.Native ProtocolRecords
open PTOP.EarlyRows PTOP.TraceModelP PTOP.TracePhysP PTOP.TracePhysLayoutP PTOP.ComposeArithmetic18P
open PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
open PTOP.LateRowsPivot PTOP.LinkModel PTOP.LinkModelPivot PVSim PVSim.Causal PVSim.Prelude PVSim.Semantic

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited aspis_core.field.wide_exact.WideExact :=
  ⟨aspis_core.field.wide_exact.WideExact.ZERO⟩

local instance : Inhabited host_commitment.Word :=
  ⟨.Base (alloc.vec.Vec.new _)⟩

local instance : Inhabited host_semantic.Column :=
  ⟨.Base (Array.repeat 1024#usize aspis_core.field.M31.ZERO)⟩

private theorem circleL_coeff_1024 {F : Type} [Field F] (order : _root_.Equiv (Fin 1024) (Fin 10 → Bool))
    (col : (Fin 10 → Bool) → F) (x y : F) :
    circleL (r := 256) x y (coefficient order col) =
      circleEval (fun i : Fin (4 * 256) => col (order i)) x y := rfl

/-! ## 3. Main C1 Payload Alignment Theorem (`hc1_pay`) -/

/-- **Main C1 Payload Alignment Theorem**: Given a `DomainValuesOk dom` and emitted Stage 2–4
columns aligned with `columnsAt23` (from `R2LGlueModelColsA`/`B`), the fibre bytes committed by
the emitted C1 pipeline (`from_fn` + `first_columns` + `write_c1_columns` + `commitment_lanes .C1`
+ `encode_lanes`) equal `(c1Leaf23 ... Native.domain r21 u).val` for every `u < 2^18`. -/
theorem c1_payload_eq_of_model_cols {E : Type} [Field E] {H T1 : Type}
    (dg : aspis_core.digest.Digest32 H) (cm : host_semantic.Commitments T1)
    (platform : I1.PlatformWord64)
    (contents : PTOP.R2L.StdTryReserveExactContents)
    (htry_arr : StdTryFromSliceArrayRow)
    (g : PTOP.SpecAttempt.Public MF E (SemanticChallenges22 MF) 10 64 22)
    (hg_order : g.order = TracePhysP.coefficientChart)
    (layout : ComposeArithmetic23P.TraceLayoutObligation23 modelPivot g
      (TraceModelP.elig modelPivot g) (TraceModelP.depR modelPivot g))
    (pre : Columns MF 10) (index : Nat) (variant : R0P.Variant)
    (r21 : Ready21)
    (dom : host_commitment.EncodingDomain) (hdom : DomainValuesOk dom)
    (noised : aspis_statement.state_only_trace.StateOnlyTraceFoundation)
    (mask_only : Array (alloc.vec.Vec aspis_core.field.M31) 10#usize)
    (d_arr : Array aspis_core.field.QM31 1024#usize)
    (messages0 : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hmsg_len : messages0.val.length = 29)
    (hnc_len : ∀ l, l < 16 → (noised.c1.val[l]!).val.length = 1024)
    (hnc_can : ∀ l, l < 16 → ∀ r, r < 1024 → CanonM31 (noised.c1.val[l]!).val[r]!)
    (hnc_model : ∀ l : Fin 16, ∀ r : Fin 1024,
      FieldInstanceVb.embed (PVQM31.absM31 (noised.c1.val[l.val]!).val[r.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 0 0
          ⟨l.val, by omega⟩ (TraceModelP.physicalRow r))
    (hmo_len : ∀ c, c < 10 → (mask_only.val[c]!).val.length = 1024)
    (hmo_can : ∀ c, c < 10 → ∀ r, r < 1024 → CanonM31 (mask_only.val[c]!).val[r]!)
    (hmo_model : ∀ c : Fin 10, ∀ r : Fin 1024,
      FieldInstanceVb.embed (PVQM31.absM31 (mask_only.val[c.val]!).val[r.val]!) =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 0 0
          ⟨16 + c.val, by omega⟩ (TraceModelP.physicalRow r))
    (hd_can : ∀ r, r < 1024 → PVQM31.CanonQM31 d_arr.val[r]!)
    (hd_model : ∀ r : Fin 1024,
      PVQM31.absQM31 d_arr.val[r.val]! =
        columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 0 0
          28 (TraceModelP.physicalRow r))
    (c1 : Array (alloc.vec.Vec aspis_core.field.M31) 26#usize)
    (first : Array host_semantic.Column 27#usize)
    (s1 : Slice (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (lanes : alloc.vec.Vec Usize)
    (words : alloc.vec.Vec host_commitment.Word)
    (msgOut : alloc.vec.Vec (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    (hc1 : core.array.from_fn 26#usize
      (host_semantic.build_with_material.closure.Insts.CoreOpsFunctionFnMutTupleUsizeVecM31 dg cm)
      (noised, mask_only) = ok c1)
    (hfirst : host_semantic.first_columns c1 d_arr = ok first)
    (hwrite : prover.write_c1_columns (alloc.vec.Vec.deref_mut messages0).1 first = ok s1)
    (hlanes : host_commitment.commitment_lanes .C1 = ok (.Ok lanes))
    (henc : host_commitment.encode_lanes dom
      (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1)) .S2
      (alloc.vec.Vec.deref lanes) (alloc.vec.Vec.new host_commitment.Word)
      (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize)) =
      ok (.Ok (), words, msgOut)) :
    ∀ u, u < 2 ^ 18 →
      PTOP.R2L.Facts.fibreModelBytes (alloc.vec.Vec.deref words) (alloc.vec.Vec.deref lanes) u =
        (c1Leaf23 modelPivot g MBase layout MWords MTower MRep pre index variant Native.domain r21 u).val := by
  obtain ⟨hc1_lo, hc1_hi⟩ := build_with_material_c1_eq dg cm platform noised mask_only c1 hc1
  have hc1_vlen : ∀ l, l < 26 → (c1.val[l]!).val.length = 1024 := fun l hl => by
    by_cases h16 : l < 16
    · rw [hc1_lo l h16]; exact hnc_len l h16
    · rw [hc1_hi l (by omega) hl]; exact hmo_len (l - 16) (by omega)
  obtain ⟨hfirst_b, hfirst_e⟩ := first_columns_eq platform htry_arr c1 d_arr first hfirst
  let c1_arrs : Fin 26 → Array aspis_core.field.M31 1024#usize :=
    fun l => Classical.choose (hfirst_b l.val l.isLt)
  have hc1_arr_spec : ∀ l : Fin 26, first.val[l.val]! = .Base (c1_arrs l) ∧
      (c1_arrs l).val = (c1.val[l.val]!).val :=
    fun l => Classical.choose_spec (hfirst_b l.val l.isLt)
  have hc1_arr_can : ∀ l : Fin 26, ∀ r, r < 1024 → CanonM31 (c1_arrs l).val[r]! := fun l r hr => by
    rw [(hc1_arr_spec l).2]
    by_cases h16 : l.val < 16
    · rw [hc1_lo l.val h16]; exact hnc_can l.val h16 r hr
    · rw [hc1_hi l.val (by omega) l.isLt]; exact hmo_can (l.val - 16) (by omega) r hr
  obtain ⟨hs1_len, hs1_base, hs1_ext⟩ := write_c1_columns_eq platform
    (alloc.vec.Vec.deref_mut messages0).1 hmsg_len first c1_arrs
    (fun l => (hc1_arr_spec l).1) hc1_arr_can d_arr hfirst_e hd_can s1 hwrite
  have hlanes_list := commitment_lanes_c1_val platform lanes hlanes
  have hmsgs_deref : (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1)).val = s1.val := by
    simp only [alloc.vec.Vec.deref, alloc.vec.Vec.deref_mut, Slice.from_val]; rfl
  have hlanes_deref : (alloc.vec.Vec.deref lanes).val = lanes.val := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
  unfold host_commitment.encode_lanes at henc
  obtain ⟨hwords_len, hwords_val⟩ := encode_lanes_loop_val platform contents dom hdom
    (alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1))
    (by rw [hmsgs_deref]; exact hs1_len)
    (alloc.vec.Vec.deref lanes) (by rw [hlanes_deref]; exact hlanes_list)
    (fun l hl r hr => by
      rw [hmsgs_deref, hs1_base ⟨l, hl⟩ r hr]; exact hc1_arr_can ⟨l, hl⟩ r hr)
    (fun r hr => by rw [hmsgs_deref, hs1_ext r hr]; exact hd_can r hr)
    27 (alloc.vec.Vec.new host_commitment.Word)
    (alloc.vec.Vec.new (Array aspis_core.field.wide_exact.WideExact 1024#usize))
    0#usize words msgOut (by simp) (by simp [alloc.vec.Vec.new])
    (fun t ht => by simp at ht) henc
  have horder_row : ∀ j : Fin 1024, g.order j = TraceModelP.physicalRow (ProtocolRecords.s2Row j) := by
    intro j
    rw [hg_order]
    rfl
  set C := columnsAt23 modelPivot g MBase layout MWords MTower pre index variant r21 0 0
  let lanesList : List Usize := [0#usize, 1#usize, 2#usize, 3#usize, 4#usize, 5#usize, 6#usize,
    7#usize, 8#usize, 9#usize, 10#usize, 11#usize, 12#usize, 13#usize,
    14#usize, 15#usize, 16#usize, 17#usize, 18#usize, 19#usize,
    20#usize, 21#usize, 22#usize, 23#usize, 24#usize, 25#usize, 28#usize]
  have hll_len : lanesList.length = 27 := rfl
  have hrange27 : List.range 27 = (List.finRange 26).map Fin.val ++ [26] := by decide
  intro u hu
  unfold PTOP.R2L.Facts.fibreModelBytes c1Leaf23
  dsimp only
  have hwords_deref : (alloc.vec.Vec.deref words).val = words.val := by
    simp only [alloc.vec.Vec.deref, Slice.from_val]
  rw [hwords_deref, hlanes_deref, hlanes_list]
  change (List.finRange 4).flatMap (fun s =>
    (List.range lanesList.length).flatMap (fun j =>
      PTOP.R2L.Facts.laneWordBytes words.val[j]! lanesList[j]! (4 * u + s.val))) = _
  rw [hll_len, hrange27]
  refine List.flatMap_congr fun s _ => ?_
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  congr 1
  · refine List.flatMap_congr fun l _ => ?_
    obtain ⟨w, hw_eq, _, hw_val⟩ := (hwords_val l.val (by omega)).1 l.isLt
    have hl_u : (lanesList[l.val]!).val = l.val := by
      rcases l with ⟨lv, hlv⟩
      match lv, hlv with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _
      | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _
      | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ =>
        simp [lanesList, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
      | _ + 26, hlv => omega
    change PTOP.R2L.Facts.laneWordBytes words.val[l.val]! lanesList[l.val]! (4 * u + s.val) = _
    rw [hw_eq]
    unfold PTOP.R2L.Facts.laneWordBytes
    simp only [hl_u, l.isLt, ↓reduceIte]
    obtain ⟨hc_m, hv_m⟩ := hw_val u hu s
    rw [← m31_rep_limb0_val _ hc_m, hv_m]
    have hce_eq : circleEval (fun i : Fin (4 * 256) =>
          FieldInstanceVb.embed (PVQM31.absM31 (((alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1)).val[l.val]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0.c0.a))
          (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2 =
        circleL (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2
          (coefficient g.order (C ⟨l.val, by omega⟩)) := by
      rw [circleL_coeff_1024]
      congr 1; funext i
      rw [hmsgs_deref, hs1_base l _ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt, (hc1_arr_spec l).2]
      change FieldInstanceVb.embed (PVQM31.absM31 (c1.val[l.val]!).val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!) =
        C ⟨l.val, by omega⟩ (g.order i)
      rw [horder_row i]
      by_cases h16 : l.val < 16
      · rw [hc1_lo l.val h16]
        exact hnc_model ⟨l.val, h16⟩ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩)
      · rw [hc1_hi l.val (by omega) l.isLt]
        have h1 := hmo_model ⟨l.val - 16, by omega⟩ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩)
        have hidx_eq : (⟨16 + (l.val - 16), by omega⟩ : Fin 29) = ⟨l.val, by omega⟩ := Fin.ext (by simp; omega)
        rw [hidx_eq] at h1; exact h1
    exact congrArg (fun x => le ((MRep.symm x) 0).val 4) hce_eq
  · obtain ⟨w, hw_eq, _, hw_val⟩ := (hwords_val 26 (by omega)).2 rfl
    have hl26 : (lanesList[26]!).val = 28 := by
      simp [lanesList, PlatformWord.usize_ofNat_val, PlatformWord.usize_lit_val]
    rw [hw_eq]
    unfold PTOP.R2L.Facts.laneWordBytes rawQ23
    simp only [hl26, show ¬ (28 < 26) by omega, ↓reduceIte]
    obtain ⟨hc_q, hv_q⟩ := hw_val u hu s
    have hce_eq : circleEval (fun i : Fin (4 * 256) =>
          PVQM31.absQM31 ((alloc.vec.Vec.deref ((alloc.vec.Vec.deref_mut messages0).2 s1)).val[28]!.val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]!).c0)
          (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2 =
        circleL (Native.domain (4 * u + s.val)).1 (Native.domain (4 * u + s.val)).2
          (coefficient g.order (C 28)) := by
      rw [circleL_coeff_1024]
      congr 1; funext i
      rw [hmsgs_deref, hs1_ext _ (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).isLt]
      change PVQM31.absQM31 d_arr.val[(ProtocolRecords.s2Row ⟨i.val, i.isLt⟩).val]! =
        C 28 (g.order i)
      rw [horder_row i]
      exact hd_model (ProtocolRecords.s2Row ⟨i.val, i.isLt⟩)
    refine List.flatMap_congr fun k _ => ?_
    have hq := qm31_rep_limbs_val (w.val[4 * u + s.val]!) k
    rw [hv_q, hce_eq] at hq
    exact congrArg (fun n => le n 4) hq.symm

end PTOP.R2L.Glue
