import R2LBridge5Queries
import R2LAttemptCEarlyDecode
import R2LAttemptCEntries

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

/-- Code-determined issued record for `trace_guard`: extends `issuedEarlyRecord`
by binding the two circle endpoints `zx, zy` from `z` and the 22 query fibre
points `cx, cy` from `fibre_point` on `queries`. -/
def issuedTraceRecord {Ch : Type} (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (queries : Array U32 22#usize) (hRev : ReverseBitsTotal) :
    PTOP.GuardModel.Public Ch :=
  { issuedEarlyRecord payload alpha with
    zx := fun i => iota (absQM31 (z.val[i.val]'(by simpa using i.isLt)).x)
    zy := fun i => iota (absQM31 (z.val[i.val]'(by simpa using i.isLt)).y)
    cx := fun q => iota (absQM31 (fibrePointOf hRev queries q).x)
    cy := fun q => iota (absQM31 (fibrePointOf hRev queries q).y) }

theorem issued_trace_inactive {Ch : Type} (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize)
    (queries : Array U32 22#usize) (hRev : ReverseBitsTotal)
    (r : Usize) (hr : r.val < 1024) :
    PTOP.GuardModel.inactive (issuedTraceRecord payload alpha z queries hRev) ⟨r.val, hr⟩ ↔
      guardNativeInactive r :=
  issued_early_inactive payload alpha r hr

/-- Coefficient conversion of a unit physical row under `coefficientChart`
is the unit vector at `inverseRow r`. -/
theorem coeff_unit_physical_row (r : Fin 1024) :
    PTOP.LateRows.coefficient PTOP.TracePhysP.coefficientChart
      (Pi.single (PTOP.GuardModel.physicalRow r) (1 : FieldInstance54.QM31)) =
      Pi.single (M := fun _ : Fin (4 * 256) => FieldInstance54.QM31)
        ⟨PVSim.Guard.inverseRow r.val, inverseRow_bound r.val⟩ 1 := by
  funext j
  change Pi.single (M := fun _ : Fin 10 → Bool => FieldInstance54.QM31)
      (PTOP.GuardModel.physicalRow r) (1 : FieldInstance54.QM31)
      (PTOP.TracePhysP.coefficientChart j) = _
  rw [← issued_early_order r, Pi.single_apply, Pi.single_apply]
  have hiff : PTOP.TracePhysP.coefficientChart j =
      PTOP.TracePhysP.coefficientChart ⟨PVSim.Guard.inverseRow r.val, inverseRow_bound r.val⟩ ↔
      j = ⟨PVSim.Guard.inverseRow r.val, inverseRow_bound r.val⟩ :=
    PTOP.TracePhysP.coefficientChart.injective.eq_iff
  by_cases hj : j = ⟨PVSim.Guard.inverseRow r.val, inverseRow_bound r.val⟩
  · rw [if_pos (hiff.mpr hj), if_pos hj]
  · rw [if_neg (fun h => hj (hiff.mp h)), if_neg hj]

/-- Zero raw guard buffer is canonical at every coordinate. -/
theorem zero_guard_raw_canonical :
    ∀ r, r < 1024 → ∀ k, k < 112 → CanonM31 (zeroGuardRaw[r]!)[k]! := by
  intro r hr k hk
  have hcell : (zeroGuardRaw[r]!)[k]! = aspis_core.field.M31.ZERO := by
    simp only [zeroGuardRaw, Array.getElem!_Nat_eq, Array.repeat_val,
      show (1024#usize).val = 1024 from rfl, show (112#usize).val = 112 from rfl,
      List.getElem!_replicate, hr, hk, ite_true]
  rw [hcell]
  exact m31_zero_canon

/-- Complete trace-guard emitted result at the code-determined issued record,
under `PlatformWord64`, canonical `alpha` and `z`, `Weights.new .S2 alpha z = ok (.Ok w)`,
in-range `queries`, and `ReverseBitsTotal`. -/
theorem B_trace_result {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (cz : EndpointCanonical z)
    (w : weights.Weights) (hw : weights.Weights.new .S2 alpha z = ok (.Ok w))
    (queries : Array U32 22#usize) (hqr : QueriesInRange queries)
    (hRev : ReverseBitsTotal) :
    prover.trace_guard w alpha queries =
      ok (if decide (PTOP.GuardModel.traceGuard (issuedTraceRecord payload alpha z queries hRev))
          then core.result.Result.Ok ()
          else core.result.Result.Err verifier.Error.Rejected) := by
  let c := issuedTraceRecord payload alpha z queries hRev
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
  -- Produce canonical values for all 6 weight kinds (1..6) and all j < 1024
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
        simpa only [ju, Usize.ofNatCore_val_eq, c, issuedTraceRecord, m] using eout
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
  -- Step 1: guard_weight_columns zeroGuardRaw w 7#usize
  obtain ⟨raw0, hraw0, craw0, hcells0⟩ := weight_columns_readback platform w 7#usize values
    (by decide) (by decide)
    (fun j hj k hk1 hk2 => ⟨(hvalues j hj k hk1 hk2).1, (hvalues j hj k hk1 hk2).2.1⟩)
    zeroGuardRaw zero_guard_raw_canonical
  -- Step 2: guard_query_columns raw0 alpha queries
  obtain ⟨raw1, hraw1, craw1, hpres1, hfilled1⟩ := guard_query_columns_readback platform hRev
    alpha ca queries hqr raw0 craw0
  -- Step 3: decode all 112 columns of raw1 to GuardModel.raw c
  have hdecode : ∀ (r : Nat) (hr : r < 1024) (k : Fin 112),
      absM31 (raw1[r]!)[k.val]! = PTOP.GuardModel.raw c ⟨r, hr⟩ k := by
    intro r hr k
    by_cases hk24 : k.val < 24
    · rw [hpres1 r hr k.val hk24, hcells0 r hr k.val k.isLt, if_pos (by change k.val < 4 * (7 - 1); omega)]
      rw [weight_limb_decode _ ⟨k.val % 4, by omega⟩]
      let ju : Usize := Usize.ofNatCore (PVSim.Guard.inverseRow r) (by have := inverseRow_bound r; scalar_tac)
      let ku : Usize := Usize.ofNatCore (k.val / 4 + 1) (by
        have hk7 : k.val / 4 + 1 < 7 := by omega
        scalar_tac)
      have hval := (hvalues ju (by rw [Usize.ofNatCore_val_eq]; exact inverseRow_bound r) ku
        (by rw [Usize.ofNatCore_val_eq]; omega) (by rw [Usize.ofNatCore_val_eq]; omega)).2.2
      simp only [ju, ku, Usize.ofNatCore_val_eq] at hval
      rw [hval]
      by_cases hk16 : k.val < 16
      · rw [dif_pos (by omega)]
        have hearly := early_model_cells platform payload alpha ca w hpoints_w hwe ⟨r, hr⟩ ⟨k.val, hk16⟩
        have hsame_raw : PTOP.GuardModel.raw c ⟨r, hr⟩ k =
            PTOP.GuardModel.raw (issuedEarlyRecord payload alpha) ⟨r, hr⟩
              (Fin.castLE (by decide) ⟨k.val, hk16⟩) := by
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
          rw [show c.order = PTOP.TracePhysP.coefficientChart from rfl,
            coeff_unit_physical_row ⟨r, hr⟩]
        · have h6 : (⟨1 + k.val / 4, by omega⟩ : Fin 7) = 6 := Fin.ext (by simp [h])
          have h1 : (⟨k.val / 4 + 1 - 5, by omega⟩ : Fin 2) = 1 := Fin.ext (by simp [h])
          rw [h6, h1]
          dsimp only [PTOP.GuardModel.rawWeight, PTOP.GuardModel.weightAt,
            PTOP.LateRows.functionals, Matrix.cons_val, LinearMap.comp_apply,
            LinearEquiv.coe_toLinearMap, PTOP.LateRows.circleL, LinearMap.coe_mk, AddHom.coe_mk]
          rw [show c.order = PTOP.TracePhysP.coefficientChart from rfl,
            coeff_unit_physical_row ⟨r, hr⟩]
    · rw [hfilled1 r hr k.val (by omega) k.isLt]
      rw [PTOP.GuardModel.raw, dif_neg hk24]
      apply congrArg (fun x => PTOP.GuardModel.limb x 0)
      dsimp only [PTOP.LateRows.fibreL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show c.order = PTOP.TracePhysP.coefficientChart from rfl, coeff_unit_physical_row ⟨r, hr⟩]
      dsimp only [c, issuedTraceRecord]
  -- Step 4: attach guard_covered_model_decision at n = 112
  have h112 : (112#usize).val ≤ 112 := by change 112 ≤ 112; omega
  have hreadback : ∀ (r : Usize) (hr : r.val < 1024),
      guardPrivateVector raw1 112#usize r = fun k =>
        PTOP.GuardModel.balancedRaw c 1023 ⟨r.val, hr⟩ (Fin.castLE h112 k) := by
    intro r hr
    funext k
    unfold guardPrivateVector
    rw [PTOP.GuardModel.balancedRaw]
    simp only [ite_apply, Pi.sub_apply]
    rw [propext (issued_trace_inactive payload alpha z queries hRev r hr)]
    have hk_lt : k.val < 112 := lt_of_lt_of_le k.isLt h112
    have hk_eq : Fin.castLE h112 k = ⟨k.val, hk_lt⟩ := rfl
    rw [hk_eq, hdecode r.val hr ⟨k.val, hk_lt⟩, hdecode 1023 (by decide) ⟨k.val, hk_lt⟩]
    rfl
  have hcov := guard_covered_model_decision hAny hPair platform c raw1 112#usize h112 craw1 hreadback
  rw [guard_covered_spec platform] at hcov
  rw [trace_guard_spec platform]
  simp only [hraw0, bind_ok, hraw1]
  change (do
    let b ← coverageModel raw1 112#usize 16 112#usize false true 0#usize
    ok (if b then core.result.Result.Ok () else core.result.Result.Err verifier.Error.Rejected)) = _
  rw [hcov, bind_tc_ok]
  rfl

/-- Named bridge `B_trace` in the completeness model's exact `traceGuard` vocabulary. -/
theorem B_trace {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (cz : EndpointCanonical z)
    (w : weights.Weights) (hw : weights.Weights.new .S2 alpha z = ok (.Ok w))
    (queries : Array U32 22#usize) (hqr : QueriesInRange queries)
    (hRev : ReverseBitsTotal) :
    prover.trace_guard w alpha queries = ok (core.result.Result.Ok ()) ↔
      PTOP.GuardModel.traceGuard (issuedTraceRecord payload alpha z queries hRev) := by
  rw [B_trace_result hAny hPair platform payload alpha ca z cz w hw queries hqr hRev]
  by_cases h : PTOP.GuardModel.traceGuard (issuedTraceRecord payload alpha z queries hRev)
  · simp [h]
  · simp [h]

theorem B_trace_rejected {Ch : Type} (hAny : StdIteratorAnyRangeUsize) (hPair : StdPairEqUsize)
    (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array K 10#usize) (ca : ValuePointCanonical alpha)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (cz : EndpointCanonical z)
    (w : weights.Weights) (hw : weights.Weights.new .S2 alpha z = ok (.Ok w))
    (queries : Array U32 22#usize) (hqr : QueriesInRange queries)
    (hRev : ReverseBitsTotal) :
    prover.trace_guard w alpha queries = ok (core.result.Result.Err verifier.Error.Rejected) ↔
      ¬ PTOP.GuardModel.traceGuard (issuedTraceRecord payload alpha z queries hRev) := by
  rw [B_trace_result hAny hPair platform payload alpha ca z cz w hw queries hqr hRev]
  by_cases h : PTOP.GuardModel.traceGuard (issuedTraceRecord payload alpha z queries hRev)
  · simp [h]
  · simp [h]

#print axioms issued_trace_inactive
#print axioms coeff_unit_physical_row
#print axioms zero_guard_raw_canonical
#print axioms B_trace_result
#print axioms B_trace
#print axioms B_trace_rejected
end PTOP.R2L.C
end
