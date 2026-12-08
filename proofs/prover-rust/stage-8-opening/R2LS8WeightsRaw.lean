import R2LBridge5
import R2LS8ClaimBytes

/-!
# Stage 8 `weights.Weights.raw` All-7-Kinds Value Spec (`R2LS8WeightsRaw`)

Proves `weights_raw_all7_spec`: for `w` returned by `weights.Weights.new .S2 alpha z = ok (.Ok w)`
on canonical `alpha` and `z`, every `(kind : Fin 7, j : Fin 1024)` call to `weights.Weights.raw w kind j`
succeeds canonically and its `absQ` value equals `PTOP.GuardModel.rawWeight c kind (s2Row j)` where
`c` is the issued record built from `(alpha, z)`.
-/

noncomputable section
namespace PTOP.R2L.S8

open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open PTOP.R2L PTOP.R2L.C PTOP.QuickPin3
open FieldInstance54

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

local instance : Inhabited aspis_core.field.QM31 := ⟨aspis_core.field.QM31.ZERO⟩

theorem iota_absQM31_eq_absQ (q : aspis_core.field.QM31) :
    iota (PVQM31.absQM31 q) = absQ q := by
  rfl

private theorem row_bit_eq_shl (i : Nat) (hi : i < 16) :
    aspis_core.r0.opening.ROW_BIT[i]! =
      U16.wrapping_shl 1#u16 (UScalar.ofNatCore i (by change i < 2 ^ 32; omega)) := by
  interval_cases i <;> simp only [aspis_core.r0.opening.ROW_BIT] <;> rfl

private theorem opening_inactive_eq_guardNativeInactive (_platform : I1.PlatformWord64)
    (r : Usize) (hr : r.val < 1024) :
    aspis_core.r0.opening.inactive r = ok (.Ok (decide (guardNativeInactive r))) := by
  have hnot : ¬ (r >= 1024#usize) := by
    intro h; change (1024#usize).val ≤ r.val at h
    have h1024 : (1024#usize).val = 1024 := rfl
    omega
  unfold aspis_core.r0.opening.inactive
  simp only [hnot, ↓reduceIte]
  rw [(inactive_word_spec r).1, bind_ok]
  have hw_lt : (inactiveWord r).val < 64 := by rw [(inactive_word_spec r).2]; omega
  rw [I2.idx_ok29 aspis_core.r0.opening.COPY_ACTIVE_ROW_MASKS (inactiveWord r) hw_lt, bind_ok]
  rw [(inactive_bit_spec r).1, bind_ok]
  have hb_lt : (inactiveBit r).val < 16 := by
    rw [(inactive_bit_spec r).2]; exact Nat.mod_lt r.val (by decide)
  rw [I2.idx_ok29 aspis_core.r0.opening.ROW_BIT (inactiveBit r) hb_lt, bind_ok]
  rw [row_bit_eq_shl (inactiveBit r).val hb_lt]
  have hbit_eq : UScalar.ofNatCore (inactiveBit r).val (by change (inactiveBit r).val < 2 ^ 32; omega) =
      guardRowBit r := by
    apply UScalar.eq_of_val_eq
    simp [guardRowBit, (inactive_bit_spec r).2]
  rw [hbit_eq, (inactive_word_spec r).2]
  simp only [lift, bind_ok, guardNativeInactive]
  apply congrArg ok
  apply congrArg core.result.Result.Ok
  exact decide_eq_decide.mpr Iff.rfl

private theorem inverseRow_perm_aux (b0 b1 b2 b3 b4 : Nat)
    (h0 : b0 < 4) (h1 : b1 < 4) (h2 : b2 < 4) (h3 : b3 < 4) (h4 : b4 < 4) :
    let s := b0 * 64 + b1 * 256 + b2 * 16 + b3 + b4 * 4
    s / 64 % 4 + 4 * (s / 256 % 4) + 16 * (s / 16 % 4) +
      64 * (s % 4) + 256 * (s / 4 % 4) =
      b0 + 4 * b1 + 16 * b2 + 64 * b3 + 256 * b4 := by
  dsimp only
  omega

private theorem s2Row_eq_inverseRow_inv (j : Fin 1024) :
    PVSim.Guard.inverseRow (PTOP.ProtocolRecords.s2Row j).val = j.val := by
  unfold PVSim.Guard.inverseRow PTOP.ProtocolRecords.s2Row
  dsimp only
  have hj := j.isLt
  have h := inverseRow_perm_aux (j.val % 4) (j.val / 4 % 4) (j.val / 16 % 4)
    (j.val / 64 % 4) (j.val / 256 % 4)
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  dsimp only at h
  rw [h]
  omega

private theorem transport_row_s2_val (platform : I1.PlatformWord64) (j : Fin 1024) :
    transport.Variant.row .S2 (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) =
      ok (Usize.ofNatCore (PTOP.ProtocolRecords.s2Row j).val
        (by have := (PTOP.ProtocolRecords.s2Row j).isLt; scalar_tac)) := by
  let ju : Usize := Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)
  obtain ⟨row, hrow, rowEq⟩ := PVSim.SourceGuard.source_row platform ju
  have heq : row = Usize.ofNatCore (PTOP.ProtocolRecords.s2Row j).val
      (by have := (PTOP.ProtocolRecords.s2Row j).isLt; scalar_tac) := by
    apply UScalar.eq_of_val_eq
    rw [rowEq, Usize.ofNatCore_val_eq]
    simpa [PTOP.ProtocolRecords.s2Row, PVSim.SourceGuard.rowPerm, ju, Usize.ofNatCore_val_eq, Nat.mul_comm]
  rw [hrow, heq]

/-- Exact model raw weight at `(kind, j)` matching `LateRowsPivot.rawVector` of `LateRowsPivot.functionals`. -/
def rawWeightModel {Ch : Type} (c : PTOP.GuardModel.Public Ch) (kind : Fin 7) (j : Fin 1024) :
    FieldInstance54.QM31 :=
  if kind.val = 0 then
    if PTOP.GuardModel.inactive c (PTOP.ProtocolRecords.s2Row j) then 1 else 0
  else
    PTOP.GuardModel.rawWeight c kind (PTOP.ProtocolRecords.s2Row j)

/-- `weights.Weights.raw w 0 j` equals `if inactive c (s2Row j) then 1 else 0`. -/
theorem weights_raw_kind0_spec {Ch : Type} (platform : I1.PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array aspis_core.field.QM31 10#usize)
    (w : weights.Weights) (hvar : w.variant = .S2)
    (j : Fin 1024) :
    ∃ out, weights.Weights.raw w 0#usize
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      CanonQM31 out ∧
      absQ out =
        (if PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) (PTOP.ProtocolRecords.s2Row j)
         then (1 : FieldInstance54.QM31) else 0) := by
  have h0v : (0#usize).val = 0 := rfl
  let ju : Usize := Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)
  let ru : Usize := Usize.ofNatCore (PTOP.ProtocolRecords.s2Row j).val
    (by have := (PTOP.ProtocolRecords.s2Row j).isLt; scalar_tac)
  have hrow : transport.Variant.row w.variant ju = ok ru := by
    rw [hvar]; exact transport_row_s2_val platform j
  have hinact : aspis_core.r0.opening.inactive ru = ok (.Ok (decide (guardNativeInactive ru))) :=
    opening_inactive_eq_guardNativeInactive platform ru (by simp [ru, (PTOP.ProtocolRecords.s2Row j).isLt])
  have hunwrap : core.result.Result.unwrap aspis_core.r0.Error.Insts.CoreFmtDebug
      (.Ok (decide (guardNativeInactive ru))) = ok (decide (guardNativeInactive ru)) := by
    rfl
  have hraw_eq : weights.Weights.raw w 0#usize ju =
      ok (if decide (guardNativeInactive ru) then aspis_core.field.QM31.ONE else aspis_core.field.QM31.ZERO) := by
    simp only [weights.Weights.raw, h0v, hrow, bind_ok, hinact, hunwrap]
    split_ifs <;> rfl
  have hiff : PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) (PTOP.ProtocolRecords.s2Row j) ↔
      guardNativeInactive ru := by
    have h := issued_early_inactive payload alpha ru (by simp [ru, (PTOP.ProtocolRecords.s2Row j).isLt])
    simpa [ru, Usize.ofNatCore_val_eq] using h
  refine ⟨if decide (guardNativeInactive ru) then aspis_core.field.QM31.ONE else aspis_core.field.QM31.ZERO,
    hraw_eq, ?_, ?_⟩
  · split_ifs
    · exact ⟨⟨by simp [CanonM31, aspis_core.field.QM31.ONE, aspis_core.field.CM31.ONE, aspis_core.field.M31.ONE, AspisV8R15.ExactTowerBase.P],
              by simp [CanonM31, aspis_core.field.QM31.ONE, aspis_core.field.CM31.ONE, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P]⟩,
            ⟨by simp [CanonM31, aspis_core.field.QM31.ONE, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P],
              by simp [CanonM31, aspis_core.field.QM31.ONE, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P]⟩⟩
    · exact ⟨⟨by simp [CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P],
              by simp [CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P]⟩,
            ⟨by simp [CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P],
              by simp [CanonM31, aspis_core.field.QM31.ZERO, aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO, AspisV8R15.ExactTowerBase.P]⟩⟩
  · by_cases hg : guardNativeInactive ru
    · simp only [hg, decide_true, ↓reduceIte, hiff.mpr hg]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [absQ, absQM31, absCM31, absM31, aspis_core.field.QM31.ONE, aspis_core.field.CM31.ONE,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ONE, aspis_core.field.M31.ZERO] <;> rfl
    · simp only [hg, decide_false, Bool.false_eq_true, ↓reduceIte,
        show ¬ PTOP.GuardModel.inactive (issuedEarlyRecord payload alpha) (PTOP.ProtocolRecords.s2Row j) from fun h => hg (hiff.mp h)]
      apply QuadraticAlgebra.ext <;> apply QuadraticAlgebra.ext <;>
        simp [absQ, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO] <;> rfl

/-- All 7 kinds of `weights.Weights.raw w kind j` on a constructed `Weights` record
return canonically and match `rawWeightModel c kind j`. -/
theorem weights_raw_all7_spec {Ch : Type} (platform : I1.PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch)
    (alpha : Array aspis_core.field.QM31 10#usize) (ca : ValuePointCanonical alpha)
    (z : Array aspis_core.circle.SecureCirclePoint 2#usize) (cz : EndpointCanonical z)
    (w : weights.Weights) (hw : weights.Weights.new .S2 alpha z = ok (.Ok w))
    (queries : Array U32 22#usize) (hRev : ReverseBitsTotal)
    (kind : Fin 7) (j : Fin 1024) :
    let c := issuedTraceRecord payload alpha z queries hRev
    ∃ out, weights.Weights.raw w
        (Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac))
        (Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)) = ok out ∧
      CanonQM31 out ∧
      absQ out = rawWeightModel c kind j := by
  dsimp only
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
  let ju : Usize := Usize.ofNatCore j.val (by have := j.isLt; scalar_tac)
  let ku : Usize := Usize.ofNatCore kind.val (by have := kind.isLt; scalar_tac)
  by_cases h0 : kind.val = 0
  · have hk0 : kind = 0 := Fin.ext h0
    subst hk0
    have h0v : (0#usize).val = 0 := rfl
    have hku0 : ku = 0#usize := UScalar.eq_of_val_eq (by simp [ku, h0v])
    obtain ⟨out, hout, cout, eout⟩ := weights_raw_kind0_spec platform payload alpha w hvar j
    refine ⟨out, by change weights.Weights.raw w ku ju = ok out; rw [hku0]; exact hout, cout, ?_⟩
    rw [eout]; rfl
  · simp only [rawWeightModel, h0, ↓reduceIte]
    by_cases hlt4 : kind.val < 4
    · obtain ⟨out, hout, cout, eout⟩ := constructor_raw_semantic platform PVSim.SourceGuard.D
        concrete_qm31_mul alpha z points w ku ju
        ⟨by simp [ku, show 1 ≤ kind.val by omega], by simp [ku, show kind.val ≤ 3 by omega]⟩
        (by simp [ju, j.isLt]) hpoints cp hw concrete_D_one
      refine ⟨out, hout, cout, ?_⟩
      rw [← iota_absQM31_eq_absQ]
      have hne4 : kind.val ≠ 4 := by omega
      have hformula : iota (PVSim.SourceGuard.D out) = iota (earlyRawFormula w kind.val j.val) := by
        simp only [earlyRawFormula, hne4, ite_false, hwp]
        rw [eout]
        simp only [ku, ju, Usize.ofNatCore_val_eq]
      change iota (PVSim.SourceGuard.D out) = _
      rw [hformula]
      have hem := early_model_weight platform payload alpha ca w hpoints_w hwe
        (PTOP.ProtocolRecords.s2Row j) ⟨kind.val - 1, by omega⟩
      rw [s2Row_eq_inverseRow_inv j] at hem
      have hkv : (kind.val - 1) + 1 = kind.val := by omega
      have hem' : iota (earlyRawFormula w kind.val j.val) =
          PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha) kind (PTOP.ProtocolRecords.s2Row j) := by
        simpa only [hkv, Fin.eta] using hem
      rw [hem']
      have hsame : PTOP.GuardModel.rawWeight c kind (PTOP.ProtocolRecords.s2Row j) =
          PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha) kind (PTOP.ProtocolRecords.s2Row j) := by
        have hcases : kind = 1 ∨ kind = 2 ∨ kind = 3 := by
          have : kind.val = 1 ∨ kind.val = 2 ∨ kind.val = 3 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hcases with rfl | rfl | rfl <;> rfl
      rw [hsame]
    · by_cases heq4 : kind.val = 4
      · obtain ⟨out, hout, cout, eout⟩ := weight_extra_raw w ju ce
        have h4v : (4#usize).val = 4 := rfl
        have hku4 : ku = 4#usize := UScalar.eq_of_val_eq (by simp [ku, heq4, h4v])
        refine ⟨out, by change weights.Weights.raw w ku ju = ok out; rw [hku4]; exact hout, cout, ?_⟩
        rw [← iota_absQM31_eq_absQ, eout]
        have hem := early_model_weight platform payload alpha ca w hpoints_w hwe
          (PTOP.ProtocolRecords.s2Row j) ⟨3, by omega⟩
        rw [s2Row_eq_inverseRow_inv j] at hem
        simp only [earlyRawFormula, show (3 + 1 : Nat) = 4 from rfl, ite_true] at hem
        have hk4 : kind = 4 := Fin.ext heq4
        rw [hk4]
        change _ = PTOP.GuardModel.rawWeight (issuedEarlyRecord payload alpha) 4 (PTOP.ProtocolRecords.s2Row j)
        simpa [ju, Usize.ofNatCore_val_eq] using hem
      · have hge5 : 5 ≤ kind.val := by omega
        let m : Fin 2 := ⟨kind.val - 5, by omega⟩
        have hkm : Usize.ofNatCore (5 + m.val) (by scalar_tac) = ku :=
          UScalar.eq_of_val_eq (by simp [ku, m, show 5 + (kind.val - 5) = kind.val by omega])
        obtain ⟨out, hout, cout, eout⟩ := endpoint_weights_raw_eval platform .S2 alpha z w ca cz hw
          m ju (by simp [ju, j.isLt])
        rw [hkm] at hout
        refine ⟨out, hout, cout, ?_⟩
        rw [← iota_absQM31_eq_absQ, eout]
        have hcases : kind = 5 ∨ kind = 6 := by
          have hkv : kind.val = 5 ∨ kind.val = 6 := by omega
          rcases hkv with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases hcases with rfl | rfl
        · dsimp only [PTOP.GuardModel.rawWeight, PTOP.GuardModel.weightAt,
            PTOP.LateRows.functionals, Matrix.cons_val, LinearMap.comp_apply,
            LinearEquiv.coe_coe, PTOP.LateRows.circleL, LinearMap.coe_mk, AddHom.coe_mk,
            c, issuedTraceRecord, issuedEarlyRecord, m]
          rw [coeff_unit_physical_row (PTOP.ProtocolRecords.s2Row j)]
          have hinv : (⟨PVSim.Guard.inverseRow (PTOP.ProtocolRecords.s2Row j).val,
              inverseRow_bound (PTOP.ProtocolRecords.s2Row j).val⟩ : Fin (4 * 256)) =
              ⟨ju.val, by simp [ju, j.isLt]⟩ := by
            apply Fin.ext; simp [ju, Usize.ofNatCore_val_eq, s2Row_eq_inverseRow_inv j]
          rw [hinv]; rfl
        · dsimp only [PTOP.GuardModel.rawWeight, PTOP.GuardModel.weightAt,
            PTOP.LateRows.functionals, Matrix.cons_val, LinearMap.comp_apply,
            LinearEquiv.coe_coe, PTOP.LateRows.circleL, LinearMap.coe_mk, AddHom.coe_mk,
            c, issuedTraceRecord, issuedEarlyRecord, m]
          rw [coeff_unit_physical_row (PTOP.ProtocolRecords.s2Row j)]
          have hinv : (⟨PVSim.Guard.inverseRow (PTOP.ProtocolRecords.s2Row j).val,
              inverseRow_bound (PTOP.ProtocolRecords.s2Row j).val⟩ : Fin (4 * 256)) =
              ⟨ju.val, by simp [ju, j.isLt]⟩ := by
            apply Fin.ext; simp [ju, Usize.ofNatCore_val_eq, s2Row_eq_inverseRow_inv j]
          rw [hinv]; rfl

#print axioms weights_raw_all7_spec

end PTOP.R2L.S8
end
