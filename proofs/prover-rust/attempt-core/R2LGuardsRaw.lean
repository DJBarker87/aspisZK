import R2LBridge5
import R2LBridge4Padding

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem row_bit_eq_shl :
    ∀ k : Fin 16,
      aspis_core.r0.opening.ROW_BIT.val[k.val]! =
        Std.U16.wrapping_shl 1#u16
          (UScalar.ofNatCore k.val (by change k.val < 2 ^ 32; have := k.isLt; omega)) := by
  simp only [aspis_core.r0.opening.ROW_BIT, Array.make_val]
  decide

attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem opening_inactive_spec (r : Usize) (hr : r.val < 1024) :
    aspis_core.r0.opening.inactive r = ok (.Ok (decide (guardNativeInactive r))) := by
  unfold aspis_core.r0.opening.inactive
  have hnotge : ¬ (r >= 1024#usize) := by
    change ¬ (1024 ≤ r.val); omega
  rw [if_neg hnotge]
  have ⟨hi, hival⟩ := inactive_word_spec r
  have ⟨hi2, hi2val⟩ := inactive_bit_spec r
  have hidx1 : Array.index_usize aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (inactiveWord r) =
      ok aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val[(inactiveWord r).val]! := by
    unfold Array.index_usize
    have h64 : (inactiveWord r).val < 64 := by rw [hival]; omega
    have hlt : (inactiveWord r).val < aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val.length := by
      rw [aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.property]; exact h64
    simp [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt,
      getElem!_pos aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS.val (inactiveWord r).val hlt]
  have h16 : (inactiveBit r).val < 16 := by rw [hi2val]; exact Nat.mod_lt r.val (by decide)
  have hidx2 : Array.index_usize aspis_core.r0.opening.ROW_BIT (inactiveBit r) =
      ok (Std.U16.wrapping_shl 1#u16
        (UScalar.ofNatCore (r.val % 16) (by change r.val % 16 < 2 ^ 32; omega))) := by
    unfold Array.index_usize
    have hlt : (inactiveBit r).val < aspis_core.r0.opening.ROW_BIT.val.length := by
      rw [aspis_core.r0.opening.ROW_BIT.property]; exact h16
    simp only [Array.getElem?_Usize_eq, List.getElem?_eq_getElem hlt]
    congr 1
    rw [← getElem!_pos aspis_core.r0.opening.ROW_BIT.val (inactiveBit r).val hlt]
    have hg := row_bit_eq_shl ⟨(inactiveBit r).val, h16⟩
    simpa [hi2val] using hg
  rw [hi, bind_ok, hidx1, bind_ok, hi2, bind_ok, hidx2, bind_ok]
  simp only [lift, bind_ok]
  have hbit : UScalar.ofNatCore (r.val % 16) (by change r.val % 16 < 2 ^ 32; omega) =
      guardRowBit r := by
    apply UScalar.eq_of_val_eq; rfl
  simp only [hival, hbit, guardNativeInactive]
  congr 2
  simp

/-- Row-order binding (`AggregateInputsMatch.row_order`) for any record with
`c.order = PTOP.TracePhysP.coefficientChart`. -/
theorem row_order_of_chart {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (horder : c.order = PTOP.TracePhysP.coefficientChart)
    (j : Fin 1024) :
    ∃ row : Usize,
      transport.Variant.row transport.Variant.S2
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok row ∧
      ∃ hlt : row.val < 1024, PTOP.GuardModel.physicalRow ⟨row.val, hlt⟩ = c.order j := by
  let ju : Usize := Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)
  obtain ⟨row, hrow, rowEq⟩ := source_row platform ju
  have hlt : row.val < 1024 := by rw [rowEq]; exact rowPerm_bound _
  refine ⟨row, hrow, hlt, ?_⟩
  rw [horder]
  change PTOP.GuardModel.physicalRow ⟨row.val, hlt⟩ =
    PTOP.GuardModel.physicalRow (PTOP.ProtocolRecords.s2Row j)
  apply congrArg PTOP.GuardModel.physicalRow
  apply Fin.ext
  simpa [PTOP.ProtocolRecords.s2Row, ju, rowPerm, Nat.mul_comm] using rowEq

/-- Kind-0 weight binding (`AggregateInputsMatch.w0_eq`) for `weights.Weights.raw w 0#usize j`. -/
theorem weights_raw_kind0 {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (w : weights.Weights) (hw : weights.Weights.new .S2 alpha z = ok (.Ok w))
    (horder : c.order = PTOP.TracePhysP.coefficientChart)
    (hinact : ∀ (r : Usize) (hr : r.val < 1024),
      PTOP.GuardModel.inactive c ⟨r.val, hr⟩ ↔ guardNativeInactive r)
    (j : Fin 1024) :
    ∃ q, weights.Weights.raw w 0#usize
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok q ∧
      CanonQM31 q ∧ absQ q = PTOP.GuardModel.weightAtFixed c 0 (c.order j) := by
  obtain ⟨points, hpoints, _⟩ := statement_points_canonical platform PVSim.SourceGuard.D
    concrete_qm31_add concrete_qm31_mul alpha ca
  obtain ⟨hvar, _, _⟩ := weight_constructor_extra_fields platform .S2 alpha z points w hpoints hw
  obtain ⟨row, hrow, hlt, hphys⟩ := row_order_of_chart platform c horder j
  have hact := opening_inactive_spec row hlt
  have hraw : weights.Weights.raw w 0#usize
      (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) =
      ok (if decide (guardNativeInactive row)
          then aspis_core.field.QM31.ONE else aspis_core.field.QM31.ZERO) := by
    unfold weights.Weights.raw
    rw [show (0#usize).val = 0 from rfl, hvar, hrow, bind_ok, hact, bind_ok]
    simp only [core.result.Result.unwrap, bind_ok]
    split <;> rfl
  refine ⟨if decide (guardNativeInactive row)
      then aspis_core.field.QM31.ONE else aspis_core.field.QM31.ZERO, hraw, ?_, ?_⟩
  · split
    · exact qm31_one_canon
    · exact qm31_zero_canon
  · unfold PTOP.GuardModel.weightAtFixed
    simp only [↓reduceIte]
    have hmem : c.order j ∈ PTOP.LinkModelPivot.allInactive (PTOP.GuardModel.physicalRow 0) c ↔
        guardNativeInactive row := by
      rw [← hphys]
      exact hinact row hlt
    by_cases hg : guardNativeInactive row
    · simp only [hg, decide_true, ↓reduceIte, hmem.mpr hg]
      simp [absQ, absQM31, absCM31, absM31, aspis_core.field.QM31.ONE,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ONE, aspis_core.field.M31.ZERO]
    · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte,
        show ¬ (c.order j ∈ PTOP.LinkModelPivot.allInactive (PTOP.GuardModel.physicalRow 0) c) from
          fun h => hg (hmem.mp h)]
      simp [absQ, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]

private theorem qm31_eq_of_limbs (x y : FieldInstance54.QM31)
    (h : ∀ l : Fin 4, PTOP.GuardModel.limb x l = PTOP.GuardModel.limb y l) : x = y := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [PTOP.GuardModel.limb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2 h3
  rcases x with ⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩
  rcases y with ⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩
  simp only at h0 h1 h2 h3
  subst h0; subst h1; subst h2; subst h3; rfl

/-- Raw trace construction and full cell-by-cell readback (`hw`, `hq`, `raw_canon`, `raw_match`),
plus all 7 weight kinds (`weights_raw_all`) for any `c` matching `issuedTraceRecord c alpha z queries hRev`. -/
theorem guard4_raw_and_weights {Ch : Type} (platform : I1.PlatformWord64)
    (c : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (cz : EndpointCanonical z)
    (w : weights.Weights) (hw : weights.Weights.new .S2 alpha z = ok (.Ok w))
    (queries : Array U32 22#usize) (hqr : QueriesInRange queries)
    (hRev : ReverseBitsTotal)
    (hTrace : issuedTraceRecord c alpha z queries hRev = c) :
    (∃ raw raw1,
      prover.guard_weight_columns zeroGuardRaw w 7#usize = ok raw ∧
      prover.guard_query_columns raw alpha queries = ok (.Ok (), raw1) ∧
      RawTraceCanon raw1 ∧ RawTraceMatches c raw1) ∧
    (∀ (j : Fin 1024) (kind : Fin 7),
      ∃ q, weights.Weights.raw w
          (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
          (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok q ∧
        CanonQM31 q ∧ absQ q = PTOP.GuardModel.weightAtFixed c kind (c.order j)) := by
  have horder : c.order = PTOP.TracePhysP.coefficientChart := by
    rw [← hTrace]; rfl
  have hinact : ∀ (r : Usize) (hr : r.val < 1024),
      PTOP.GuardModel.inactive c ⟨r.val, hr⟩ ↔ guardNativeInactive r := by
    intro r hr
    rw [← hTrace]
    exact issued_trace_inactive c alpha z queries hRev r hr
  obtain ⟨points, hpoints, cp⟩ := statement_points_canonical platform PVSim.SourceGuard.D
    concrete_qm31_add concrete_qm31_mul alpha ca
  obtain ⟨hvar, hwp, hwe⟩ := weight_constructor_extra_fields platform .S2 alpha z points w hpoints hw
  have hpoints_w : aspis_core.state_only_prefix.r0.statement_points alpha = ok w.points := by
    rw [hwp]; exact hpoints
  have ce : ∀ i, i < 2 → CanonQM31 w.extra.val[i]! := by
    intro i hi
    rw [hwe]
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · exact ca 8 (by decide)
    · exact ca 9 (by decide)
  have hraw_all : ∀ (j : Nat) (hj : j < 1024) (kind : Nat) (hk1 : 1 ≤ kind) (hk2 : kind < 7),
      ∃ out, weights.Weights.raw w (Usize.ofNatCore kind (by scalar_tac))
          (Usize.ofNatCore j (by scalar_tac)) = ok out ∧
        CanonQM31 out ∧
        iota (absQM31 out) =
          if hk4 : kind < 5 then
            iota (earlyRawFormula w kind j)
          else
            PTOP.ProtocolRecords.circleEval (n := 256)
              (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31) ⟨j, by omega⟩ 1)
              (c.zx ⟨kind - 5, by omega⟩) (c.zy ⟨kind - 5, by omega⟩) := by
    intro j hj kind hk1 hk2
    let ju : Usize := Usize.ofNatCore j (by scalar_tac)
    let ku : Usize := Usize.ofNatCore kind (by scalar_tac)
    by_cases hlt4 : kind < 4
    · obtain ⟨out, hout, cout, eout⟩ := constructor_raw_semantic platform PVSim.SourceGuard.D
        concrete_qm31_mul alpha z points w ku ju ⟨by simp [ku]; omega, by simp [ku]; omega⟩
        (by simp [ju]; exact hj) hpoints cp hw concrete_D_one
      refine ⟨out, hout, cout, ?_⟩
      have hk5 : kind < 5 := by omega
      rw [dif_pos hk5]
      have hne4 : kind ≠ 4 := by omega
      simp only [earlyRawFormula, hne4, ite_false, hwp]
      change iota (PVSim.SourceGuard.D out) = _
      rw [eout]
      simp only [ku, ju, Usize.ofNatCore_val_eq]
    · by_cases heq4 : kind = 4
      · obtain ⟨out, hout, cout, eout⟩ := weight_extra_raw w ju ce
        have hku4 : ku = 4#usize := UScalar.eq_of_val_eq (by simp [ku, heq4])
        refine ⟨out, by change weights.Weights.raw w ku ju = ok out; rw [hku4]; exact hout, cout, ?_⟩
        rw [dif_pos (by omega)]
        simp only [earlyRawFormula, heq4, ite_true]
        rw [eout]
        simp only [ju, Usize.ofNatCore_val_eq]
      · have hge5 : 5 ≤ kind := by omega
        let m : Fin 2 := ⟨kind - 5, by omega⟩
        have hkm : Usize.ofNatCore (5 + m.val) (by scalar_tac) = ku :=
          UScalar.eq_of_val_eq (by simp [ku, m]; omega)
        obtain ⟨out, hout, cout, eout⟩ := endpoint_weights_raw_eval platform .S2 alpha z w ca cz hw
          m ju (by simp [ju]; exact hj)
        rw [hkm] at hout
        refine ⟨out, hout, cout, ?_⟩
        rw [dif_neg (by omega)]
        rw [← hTrace]
        simpa only [ju, Usize.ofNatCore_val_eq, issuedTraceRecord, m] using eout
  let values : Nat → Nat → K := fun j kind =>
    if h : j < 1024 ∧ 1 ≤ kind ∧ kind < 7 then
      Classical.choose (hraw_all j h.1 kind h.2.1 h.2.2)
    else aspis_core.field.QM31.ZERO
  have hvalues : ∀ (j : Usize) (hj : j.val < 1024) (kind : Usize) (hk1 : 1 ≤ kind.val) (hk2 : kind.val < 7),
      weights.Weights.raw w kind j = ok (values j.val kind.val) ∧
      CanonQM31 (values j.val kind.val) ∧
      iota (absQM31 (values j.val kind.val)) =
        if hk4 : kind.val < 5 then
          iota (earlyRawFormula w kind.val j.val)
        else
          PTOP.ProtocolRecords.circleEval (n := 256)
            (Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31) ⟨j.val, by omega⟩ 1)
            (c.zx ⟨kind.val - 5, by omega⟩) (c.zy ⟨kind.val - 5, by omega⟩) := by
    intro j hj kind hk1 hk2
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hraw_all j.val hj kind.val hk1 hk2)
    have hjeq : Usize.ofNatCore j.val j.hBounds = j := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq _)
    have hkeq : Usize.ofNatCore kind.val kind.hBounds = kind := UScalar.eq_of_val_eq (Usize.ofNatCore_val_eq _)
    have h1' : weights.Weights.raw w kind j = ok (Classical.choose (hraw_all j.val hj kind.val hk1 hk2)) := by
      have hc := congrArg₂ (weights.Weights.raw w) hkeq.symm hjeq.symm
      exact hc.trans h1
    dsimp only [values]
    rw [dif_pos ⟨hj, hk1, hk2⟩]
    exact ⟨h1', h2, h3⟩
  obtain ⟨raw0, hraw0, craw0, hcells0⟩ := weight_columns_readback platform w 7#usize values
    (by decide) (by decide)
    (fun j hj k hk1 hk2 => ⟨(hvalues j hj k hk1 hk2).1, (hvalues j hj k hk1 hk2).2.1⟩)
    zeroGuardRaw zero_guard_raw_canonical
  obtain ⟨raw1, hraw1, craw1, hpres1, hfilled1⟩ := guard_query_columns_readback platform hRev
    alpha ca queries hqr raw0 craw0
  have hdecode : ∀ (r : Fin 1024) (k : Fin 112),
      absM31 (raw1[r.val]!)[k.val]! = PTOP.GuardModel.raw c r k := by
    intro r k
    by_cases hk24 : k.val < 24
    · rw [hpres1 r.val r.isLt k.val hk24, hcells0 r.val r.isLt k.val k.isLt,
        if_pos (by change k.val < 4 * (7 - 1); omega)]
      rw [weight_limb_decode _ ⟨k.val % 4, by omega⟩]
      let ju : Usize := Usize.ofNatCore (PVSim.Guard.inverseRow r.val)
        (by have := inverseRow_bound r.val; scalar_tac)
      let ku : Usize := Usize.ofNatCore (k.val / 4 + 1) (by
        have hk7 : k.val / 4 + 1 < 7 := by omega
        scalar_tac)
      have hval := (hvalues ju (by rw [Usize.ofNatCore_val_eq]; exact inverseRow_bound r.val) ku
        (by rw [Usize.ofNatCore_val_eq]; omega) (by rw [Usize.ofNatCore_val_eq]; omega)).2.2
      simp only [ju, ku, Usize.ofNatCore_val_eq] at hval
      rw [hval]
      by_cases hk16 : k.val < 16
      · rw [dif_pos (by omega)]
        have hearly := early_model_cells platform c alpha ca w hpoints_w hwe r ⟨k.val, hk16⟩
        have hsame_raw : PTOP.GuardModel.raw c r k =
            PTOP.GuardModel.raw (issuedEarlyRecord c alpha) r
              (Fin.castLE (by decide) ⟨k.val, hk16⟩) := by
          rw [← hTrace]
          simp only [PTOP.GuardModel.raw, hk24, dif_pos, Fin.castLE_mk]
          apply congrArg (fun x => PTOP.GuardModel.limb x ⟨k.val % 4, by omega⟩)
          have hkind_cases : k.val / 4 = 0 ∨ k.val / 4 = 1 ∨ k.val / 4 = 2 ∨ k.val / 4 = 3 := by omega
          rcases hkind_cases with h | h | h | h
          · have h1 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 1 := Fin.ext (by simp [h])
            rw [h1]; rfl
          · have h2 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 2 := Fin.ext (by simp [h])
            rw [h2]; rfl
          · have h3 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 3 := Fin.ext (by simp [h])
            rw [h3]; rfl
          · have h4 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 4 := Fin.ext (by simp [h])
            rw [h4]; rfl
        rw [hsame_raw, hearly]
      · rw [dif_neg (by omega)]
        rw [PTOP.GuardModel.raw, dif_pos hk24]
        apply congrArg (fun x => PTOP.GuardModel.limb x ⟨k.val % 4, by omega⟩)
        have hkind_cases : k.val / 4 = 4 ∨ k.val / 4 = 5 := by omega
        rcases hkind_cases with h | h
        · have h5 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 5 := Fin.ext (by simp [h])
          have h0 : (⟨k.val / 4 + 1 - 5, by omega⟩ : Fin 2) = 0 := Fin.ext (by simp [h])
          rw [h5, h0]
          dsimp only [PTOP.GuardModel.rawWeight, PTOP.GuardModel.weightAt,
            PTOP.LateRows.functionals, Matrix.cons_val, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, PTOP.LateRows.circleL, LinearMap.coe_mk, AddHom.coe_mk]
          rw [horder, coeff_unit_physical_row r]
        · have h6 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 6 := Fin.ext (by simp [h])
          have h1 : (⟨k.val / 4 + 1 - 5, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [h])
          rw [h6, h1]
          dsimp only [PTOP.GuardModel.rawWeight, PTOP.GuardModel.weightAt,
            PTOP.LateRows.functionals, Matrix.cons_val, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, PTOP.LateRows.circleL, LinearMap.coe_mk, AddHom.coe_mk]
          rw [horder, coeff_unit_physical_row r]
    · rw [hfilled1 r.val r.isLt k.val (by omega) k.isLt]
      rw [PTOP.GuardModel.raw, dif_neg hk24]
      apply congrArg (fun x => PTOP.GuardModel.limb x 0)
      dsimp only [PTOP.LateRows.fibreL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [horder, coeff_unit_physical_row r, ← hTrace]
      rfl
  constructor
  · exact ⟨raw0, raw1, hraw0, hraw1, fun r k => craw1 r.val r.isLt k.val k.isLt, hdecode⟩
  · intro j kind
    by_cases hk0 : kind.val = 0
    · have hkfin : kind = 0 := Fin.ext hk0
      subst hkfin
      have h0u : Usize.ofNatCore (0 : Fin 7).val (by scalar_tac) = 0#usize :=
        UScalar.eq_of_val_eq rfl
      rw [h0u]
      exact weights_raw_kind0 platform c alpha ca z w hw horder hinact j
    · have hk1 : 1 ≤ kind.val := by omega
      have hk2 : kind.val < 7 := kind.isLt
      let ju : Usize := Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)
      let ku : Usize := Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac)
      have hv := hvalues ju (by rw [Usize.ofNatCore_val_eq]; exact j.isLt)
        ku (by rw [Usize.ofNatCore_val_eq]; exact hk1)
        (by rw [Usize.ofNatCore_val_eq]; exact hk2)
      refine ⟨values j.val kind.val, ?_, ?_, ?_⟩
      · simpa [ju, ku] using hv.1
      · simpa [ju, ku] using hv.2.1
      · unfold PTOP.GuardModel.weightAtFixed
        have hkne : kind ≠ 0 := fun h => hk0 (congrArg Fin.val h)
        rw [if_neg hkne]
        let r : Fin 1024 := ⟨rowPerm j.val, rowPerm_bound j.val⟩
        have hinv : PVSim.Guard.inverseRow r.val = j.val :=
          inverse_rowPerm j.val j.isLt
        have hphys : PTOP.GuardModel.physicalRow r = c.order j := by
          rw [horder]
          change PTOP.GuardModel.physicalRow r =
            PTOP.GuardModel.physicalRow (PTOP.ProtocolRecords.s2Row j)
          apply congrArg PTOP.GuardModel.physicalRow
          apply Fin.ext
          simp [r, PTOP.ProtocolRecords.s2Row, rowPerm, Nat.mul_comm]
        rw [← hphys]
        apply qm31_eq_of_limbs
        intro l
        have hcol_lt : 4 * (kind.val - 1) + l.val < 24 := by omega
        let col : Fin 112 := ⟨4 * (kind.val - 1) + l.val, by omega⟩
        have hd := hdecode r col
        rw [hpres1 r.val r.isLt col.val hcol_lt, hcells0 r.val r.isLt col.val col.isLt,
          if_pos (by change col.val < 4 * (7 - 1); omega)] at hd
        have hdiv : col.val / 4 + 1 = kind.val := by
          change (4 * (kind.val - 1) + l.val) / 4 + 1 = kind.val; omega
        have hmod : col.val % 4 = l.val := by
          change (4 * (kind.val - 1) + l.val) % 4 = l.val; omega
        rw [hinv, hdiv] at hd
        have hlfin : (⟨col.val % 4, by omega⟩ : Fin 4) = l := Fin.ext hmod
        rw [weight_limb_decode _ ⟨col.val % 4, by omega⟩, hlfin] at hd
        rw [PTOP.GuardModel.raw, dif_pos hcol_lt] at hd
        have hkfin' : (⟨1 + col.val / 4, by omega⟩ : Fin 7) = kind :=
          Fin.ext (by change 1 + col.val / 4 = kind.val; omega)
        rw [hkfin', hlfin] at hd
        exact hd

#print axioms opening_inactive_spec
#print axioms row_order_of_chart
#print axioms weights_raw_kind0
#print axioms guard4_raw_and_weights

end PTOP.R2L.C
end
