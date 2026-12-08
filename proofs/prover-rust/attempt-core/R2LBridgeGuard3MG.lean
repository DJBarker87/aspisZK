import R2LBridgeGuard3Cells
import R2LAttemptCCoverageHelpers
import R2LAttemptCCoverageMG
import R2LAttemptCCoverageSemantics
import R2LAttemptCCoverageAtModel
import R2LAttemptCCoverageClaimsTail

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local instance : Inhabited K := ⟨aspis_core.field.QM31.ZERO⟩

theorem qm31_mul_m31_refines (x : K) (y : aspis_core.field.M31)
    (cx : ValueCanonical x) (cy : CanonM31 y) :
    ∃ out, aspis_core.field.QM31.mul_m31 x y = ok out ∧ ValueCanonical out ∧
      iota (absQM31 out) = iota (absQM31 x) * (y.val : FieldInstance54.QM31) := by
  obtain ⟨a0, ha0, ca0, ea0⟩ := m31_mul_refines x.c0.a y cx.1.1 cy
  obtain ⟨b0, hb0, cb0, eb0⟩ := m31_mul_refines x.c0.b y cx.1.2 cy
  obtain ⟨a1, ha1, ca1, ea1⟩ := m31_mul_refines x.c1.a y cx.2.1 cy
  obtain ⟨b1, hb1, cb1, eb1⟩ := m31_mul_refines x.c1.b y cx.2.2 cy
  refine ⟨{ c0 := { a := a0, b := b0 }, c1 := { a := a1, b := b1 } }, ?_, ⟨⟨ca0, cb0⟩, ⟨ca1, cb1⟩⟩, ?_⟩
  · simp only [aspis_core.field.QM31.mul_m31, aspis_core.field.CM31.mul_m31,
      ha0, hb0, ha1, hb1, bind_ok]
  · rw [qm31_natCast_eq]
    have hy : absM31 y = (y.val : FieldInstance54.M31) := rfl
    simp only [iota, RingEquiv.refl_apply, absQM31, absCM31, ea0, eb0, ea1, eb1, hy]
    ext <;> simp [mul_zero, add_zero, sub_zero, zero_mul] <;> rfl

theorem m31_one_canon : CanonM31 aspis_core.field.M31.ONE := by
  unfold CanonM31 aspis_core.field.M31.ONE; decide

theorem m31_pow_loop_refines (exp : U64) (base acc : aspis_core.field.M31)
    (cb : CanonM31 base) (ca : CanonM31 acc) :
    ∃ out, aspis_core.field.M31.pow_loop exp base acc = ok out ∧ CanonM31 out ∧
      absM31 out = absM31 acc * absM31 base ^ exp.val := by
  generalize hn : exp.val = n
  induction n using Nat.strong_induction_on generalizing exp base acc with
  | h n ih =>
    by_cases positive : 0 < exp.val
    · have hgt : exp > 0#u64 := by scalar_tac
      obtain ⟨next, he, cn, decoded⟩ : ∃ next,
          (if (exp &&& 1#u64) = 1#u64 then aspis_core.field.M31.mul acc base else ok acc) = ok next ∧
          CanonM31 next ∧ absM31 next = (if exp.val % 2 = 1 then absM31 acc * absM31 base else absM31 acc) := by
        by_cases odd : exp.val % 2 = 1
        · obtain ⟨out, ho, co, eo⟩ := m31_mul_refines acc base ca cb
          exact ⟨out, by rw [if_pos ((weight_power_low_bit exp).mpr odd), ho], co, by rw [if_pos odd]; exact eo⟩
        · exact ⟨acc, by rw [if_neg (fun h => odd ((weight_power_low_bit exp).mp h))], ca, by rw [if_neg odd]⟩
      obtain ⟨sq, hs, cs, ds⟩ := m31_mul_refines base base cb cb
      let half := U64.wrapping_shr exp 1#u32
      have hv : half.val = exp.val / 2 := weight_power_shift exp
      have less : half.val < n := by rw [hv]; omega
      obtain ⟨out, ho, co, eo⟩ := ih half.val less half sq next cs cn rfl
      refine ⟨out, ?_, co, ?_⟩
      · unfold aspis_core.field.M31.pow_loop at ho ⊢
        rw [loop]
        simpa only [aspis_core.field.M31.pow_loop.body, hgt, ite_true, lift, bind_ok, he, hs, half] using ho
      · rw [← hn, eo, decoded, ds, hv]
        exact (weight_power_halving (absM31 acc) (absM31 base) exp.val).symm
    · have hnot : ¬ exp > 0#u64 := by scalar_tac
      refine ⟨acc, ?_, ca, ?_⟩
      · unfold aspis_core.field.M31.pow_loop
        rw [loop]
        simp only [aspis_core.field.M31.pow_loop.body, hnot, ite_false, bind_ok]
      · have hz : exp.val = 0 := by omega
        rw [← hn, hz, pow_zero, mul_one]

theorem m31_pow_refines (base : aspis_core.field.M31) (exp : U64) (cb : CanonM31 base) :
    ∃ out, aspis_core.field.M31.pow base exp = ok out ∧ CanonM31 out ∧
      absM31 out = absM31 base ^ exp.val := by
  have h1 : absM31 aspis_core.field.M31.ONE = 1 := by
    unfold absM31 aspis_core.field.M31.ONE; rfl
  obtain ⟨out, ho, co, eo⟩ := m31_pow_loop_refines exp base aspis_core.field.M31.ONE cb m31_one_canon
  exact ⟨out, ho, co, by simpa only [h1, one_mul] using eo⟩

theorem coverage_weight_model (platform : PlatformWord64) (lane i : Usize)
    (hi : i.val < 10) :
    ∃ out, prover.guard3.coverage_weight lane i = ok out ∧ CanonM31 out ∧
      out.val = 3 + 22 * i.val + (if lane.val = 27 then 16 * (17 + 8 * i.val) else 0) ∧
      (out.val : FieldInstance54.QM31) = PTOP.GuardModel.semanticWeight lane.val i.val := by
  rw [guard3_coverage_weight_spec]
  have h1 : (Usize.wrapping_mul 22#usize i).val = 22 * i.val := by
    rw [I2.wrap_mul_small platform 22#usize i (by change 22 * i.val < 65536; omega)]; rfl
  have h2 : (Usize.wrapping_add 3#usize (Usize.wrapping_mul 22#usize i)).val = 3 + 22 * i.val := by
    rw [I2.wrap_add_small platform 3#usize _ (by rw [h1]; change 3 + 22 * i.val < 65536; omega), h1]; rfl
  have hlane : lane = 27#usize ↔ lane.val = 27 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; exact h
  have h3 : (if lane = 27#usize
      then Usize.wrapping_mul 16#usize (Usize.wrapping_add 17#usize (Usize.wrapping_mul 8#usize i))
      else 0#usize).val = if lane.val = 27 then 16 * (17 + 8 * i.val) else 0 := by
    by_cases h27 : lane.val = 27
    · rw [if_pos (hlane.mpr h27), if_pos h27]
      have ha : (Usize.wrapping_mul 8#usize i).val = 8 * i.val := by
        rw [I2.wrap_mul_small platform 8#usize i (by change 8 * i.val < 65536; omega)]; rfl
      have hb : (Usize.wrapping_add 17#usize (Usize.wrapping_mul 8#usize i)).val = 17 + 8 * i.val := by
        rw [I2.wrap_add_small platform 17#usize _ (by rw [ha]; change 17 + 8 * i.val < 65536; omega), ha]; rfl
      rw [I2.wrap_mul_small platform 16#usize _ (by rw [hb]; change 16 * (17 + 8 * i.val) < 65536; omega), hb]; rfl
    · rw [if_neg (fun h => h27 (hlane.mp h)), if_neg h27]; rfl
  let i1 := Usize.wrapping_mul 22#usize i
  let i2 := Usize.wrapping_add 3#usize i1
  let i3 := if lane = 27#usize
    then Usize.wrapping_mul 16#usize (Usize.wrapping_add 17#usize (Usize.wrapping_mul 8#usize i))
    else 0#usize
  have hsum : (Usize.wrapping_add i2 i3).val =
      3 + 22 * i.val + (if lane.val = 27 then 16 * (17 + 8 * i.val) else 0) := by
    rw [I2.wrap_add_small platform i2 i3 (by rw [h2, h3]; split <;> omega), h2, h3]
  have hcast : (UScalar.cast .U32 (Usize.wrapping_add i2 i3)).val =
      3 + 22 * i.val + (if lane.val = 27 then 16 * (17 + 8 * i.val) else 0) := by
    rw [PVSourcePort.cast_nat, UScalarTy.U32_numBits_eq, hsum, Nat.mod_eq_of_lt (by split <;> omega)]
  refine ⟨UScalar.cast .U32 (Usize.wrapping_add i2 i3), rfl, ?_, hcast, ?_⟩
  · unfold CanonM31
    rw [hcast]
    change _ < 2147483647
    split <;> omega
  · rw [hcast]; rfl

theorem bit_eq_decide_div (row j : Nat) :
    PTOP.GuardModel.bit row j = decide (row / 2 ^ (9 - j) % 2 ≠ 0) := by
  unfold PTOP.GuardModel.bit
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hlt : row / 2 ^ (9 - j) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : row / 2 ^ (9 - j) % 2 = 1 <;> simp [h] <;> omega

theorem bit_ne_zero_eq (platform : PlatformWord64) (row j : Usize) (shift : U32)
    (hj : j.val < 10) (hshift : shift.val = 10 - j.val) :
    ((Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize) != 0#usize) =
      PTOP.GuardModel.bit row.val j.val := by
  rw [bit_eq_decide_div, ← coverage_at_bit platform row j shift hj hshift]
  let b := Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize
  change (b != 0#usize) = decide (b.val ≠ 0)
  by_cases h : b = 0#usize
  · rw [h]; decide
  · have hv : b.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
    have hne : (b != 0#usize) = true := bne_iff_ne.mpr h
    rw [hne, decide_eq_true hv]

theorem coverage_initial_loop_model (platform : PlatformWord64)
    (lane row : Usize) (fuel : Nat) (v : aspis_core.field.M31) (j : Usize) (shift : U32)
    (hfuel : j.val + fuel = 10) (hshift : shift.val = 10 - j.val) (cv : CanonM31 v) :
    ∃ out, coverageInitialModel lane row fuel v j shift = ok out ∧ CanonM31 out ∧
      absM31 out = absM31 v + ∑ t ∈ Finset.range fuel,
        if PTOP.GuardModel.bit row.val (j.val + t) then
          ((3 + 22 * (j.val + t) + if lane.val = 27 then 16 * (17 + 8 * (j.val + t)) else 0 : Nat) : FieldInstance54.M31)
        else 0 := by
  induction fuel generalizing v j shift with
  | zero =>
    refine ⟨v, by simp only [coverageInitialModel], cv, by simp⟩
  | succ fuel ih =>
    have hj : j.val < 10 := by omega
    have hbit_iff := bit_ne_zero_eq platform row j shift hj hshift
    obtain ⟨v1, hv1, cv1, ev1⟩ : ∃ v1,
        coverageInitialAction lane row v (U32.wrapping_sub shift 1#u32) j = ok v1 ∧ CanonM31 v1 ∧
        absM31 v1 = absM31 v +
          if PTOP.GuardModel.bit row.val j.val then
            ((3 + 22 * j.val + if lane.val = 27 then 16 * (17 + 8 * j.val) else 0 : Nat) : FieldInstance54.M31)
          else 0 := by
      unfold coverageInitialAction
      by_cases hb : PTOP.GuardModel.bit row.val j.val = true
      · have hb' : ((Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize) != 0#usize) = true := by
          rw [hbit_iff, hb]
        obtain ⟨w, hw, cw, ew, _⟩ := coverage_weight_model platform lane j hj
        obtain ⟨v1, ha, ca, ea⟩ := m31_add_refines v w cv cw
        refine ⟨v1, ?_, ca, ?_⟩
        · simp only [hb', ite_true, hw, bind_ok, ha]
        · simp only [hb, ite_true, ea, show absM31 w = (w.val : FieldInstance54.M31) from rfl, ew]
      · have hb' : ((Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize) != 0#usize) = false := by
          rw [hbit_iff]; cases h : PTOP.GuardModel.bit row.val j.val <;> simp_all
        refine ⟨v, ?_, cv, ?_⟩
        · simp only [hb', Bool.false_eq_true, ite_false]
        · rw [if_neg hb, add_zero]
    have hnext := indexed_usize_progress platform 10 (by decide) j hj
    have hshift1 : (U32.wrapping_sub shift 1#u32).val = 10 - (Usize.wrapping_add j 1#usize).val := by
      rw [PVSourcePort.M31.wrap_sub_val shift 1#u32 (by change 1 ≤ shift.val; omega), hnext]
      change shift.val - 1 = 10 - (j.val + 1); omega
    obtain ⟨out, hout, cout, eout⟩ := ih v1 (Usize.wrapping_add j 1#usize) (U32.wrapping_sub shift 1#u32)
      (by omega) hshift1 cv1
    refine ⟨out, ?_, cout, ?_⟩
    · simp only [coverageInitialModel, hj, ite_true, hv1, bind_ok, hout]
    · rw [eout, ev1, Finset.sum_range_succ']
      simp only [hnext, Nat.add_zero]
      have hsh : ∑ t ∈ Finset.range fuel,
          (if PTOP.GuardModel.bit row.val (j.val + 1 + t) then
            ((3 + 22 * (j.val + 1 + t) + if lane.val = 27 then 16 * (17 + 8 * (j.val + 1 + t)) else 0 : Nat) : FieldInstance54.M31)
          else 0) =
          ∑ t ∈ Finset.range fuel,
          (if PTOP.GuardModel.bit row.val (j.val + (t + 1)) then
            ((3 + 22 * (j.val + (t + 1)) + if lane.val = 27 then 16 * (17 + 8 * (j.val + (t + 1))) else 0 : Nat) : FieldInstance54.M31)
          else 0) := by
        apply Finset.sum_congr rfl; intro t _; ring_nf
      rw [hsh]; abel

theorem qm31_embed_m31 (x : FieldInstance54.M31) :
    (⟨⟨x, 0⟩, ⟨0, 0⟩⟩ : FieldInstance54.QM31) = algebraMap FieldInstance54.M31 FieldInstance54.QM31 x := rfl

theorem coverage_initial_model (platform : PlatformWord64)
    (lane row exponent : Usize) (hexp : exponent.val ≤ 26) :
    ∃ out, prover.guard3.coverage_initial lane row exponent = ok out ∧ ValueCanonical out ∧
      iota (absQM31 out) =
        (∑ j : Fin 10, if PTOP.GuardModel.bit row.val j.val then
          PTOP.GuardModel.semanticWeight lane.val j.val else 0) ^ exponent.val +
        if lane.val = 27 then 1 else 0 := by
  obtain ⟨v, hv, cv, ev⟩ := coverage_initial_loop_model platform lane row 10 aspis_core.field.M31.ZERO
    0#usize 10#u32 (by decide) (by decide) m31_zero_canon
  have hexp64 : (UScalar.cast .U64 exponent).val = exponent.val := by
    rw [PVSourcePort.cast_nat, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨m, hm, cm, em⟩ := m31_pow_refines v (UScalar.cast .U64 exponent) cv
  obtain ⟨z, hz, cz, ez⟩ := from_m31_refines m cm
  have hsum_cast : (m.val : FieldInstance54.QM31) =
      (∑ j : Fin 10, if PTOP.GuardModel.bit row.val j.val then
        PTOP.GuardModel.semanticWeight lane.val j.val else 0) ^ exponent.val := by
    have hm_eq : (m.val : FieldInstance54.M31) = absM31 m := rfl
    rw [qm31_natCast_eq, hm_eq, em, hexp64, ev]
    have hz0 : absM31 aspis_core.field.M31.ZERO = 0 := by
      unfold absM31 aspis_core.field.M31.ZERO; rfl
    rw [hz0, zero_add, qm31_embed_m31, map_pow, map_sum, ← Fin.sum_univ_eq_sum_range _ 10]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
    by_cases hb : PTOP.GuardModel.bit row.val j.val = true
    · simp only [hb, ite_true, PTOP.GuardModel.semanticWeight, map_natCast]
    · rw [if_neg hb, if_neg hb, map_zero]
  by_cases h27 : lane = 27#usize
  · have h27v : lane.val = 27 := by rw [h27]; rfl
    obtain ⟨out, ho, co, eo⟩ := qm31_add_refines z aspis_core.field.QM31.ONE cz value_one_canonical
    refine ⟨out, ?_, co, ?_⟩
    · rw [guard3_coverage_initial_spec platform, hv, bind_ok, hm, bind_ok, hz, bind_ok, if_pos h27, ho]
    · rw [eo, map_add, ez, hsum_cast, if_pos h27v, absQM31_one, map_one]
  · have h27v : lane.val ≠ 27 := fun h => h27 (UScalar.eq_of_val_eq h)
    refine ⟨z, ?_, cz, ?_⟩
    · rw [guard3_coverage_initial_spec platform, hv, bind_ok, hm, bind_ok, hz, bind_ok, if_neg h27]
    · rw [ez, hsum_cast, if_neg h27v, add_zero]

def coverageLinearTerm {Ch : Type} (c : PTOP.GuardModel.Public Ch) (lane row round j : Nat) :
    FieldInstance54.QM31 :=
  if h : j < 10 then
    if j < round then c.alpha ⟨j, h⟩ * PTOP.GuardModel.semanticWeight lane j
    else if round < j ∧ PTOP.GuardModel.bit row j then PTOP.GuardModel.semanticWeight lane j else 0
  else 0

theorem coverage_linear_loop_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row round : Usize)
    (fuel : Nat) (v : K) (j : Usize) (shift : U32)
    (hfuel : j.val + fuel = 10) (hshift : shift.val = 10 - j.val) (cv : ValueCanonical v) :
    ∃ out, coverageLinearModel alpha lane row round fuel v j shift = ok out ∧ ValueCanonical out ∧
      iota (absQM31 out) = iota (absQM31 v) + ∑ t ∈ Finset.range fuel,
        coverageLinearTerm (issuedEarlyRecord payload alpha) lane.val row.val round.val (j.val + t) := by
  induction fuel generalizing v j shift with
  | zero =>
    refine ⟨v, by simp only [coverageLinearModel], cv, by simp⟩
  | succ fuel ih =>
    have hj : j.val < 10 := by omega
    obtain ⟨v1, hv1, cv1, ev1⟩ : ∃ v1,
        coverageLinearAction alpha lane row round v (U32.wrapping_sub shift 1#u32) j = ok v1 ∧
        ValueCanonical v1 ∧
        iota (absQM31 v1) = iota (absQM31 v) +
          coverageLinearTerm (issuedEarlyRecord payload alpha) lane.val row.val round.val j.val := by
      unfold coverageLinearAction coverageLinearTerm
      rw [dif_pos hj]
      by_cases hlt : j < round
      · have hltv : j.val < round.val := hlt
        obtain ⟨w, hw, cw, _, ew⟩ := coverage_weight_model platform lane j hj
        have calpha : ValueCanonical alpha[j.val]! := by rw [Array.getElem!_Nat_eq]; exact ca j.val hj
        obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_mul_m31_refines alpha[j.val]! w calpha cw
        obtain ⟨v1, ha, cva, ea⟩ := qm31_add_refines v q1 cv cq1
        refine ⟨v1, ?_, cva, ?_⟩
        · simp only [hlt, ite_true, hw, hq1, bind_ok, ha]
        · rw [if_pos hltv, ea, map_add, eq1, ew, Array.getElem!_Nat_eq]
          rfl
      · have hnotlt : ¬ j.val < round.val := hlt
        rw [if_neg hlt, if_neg hnotlt]
        by_cases hgt : j > round
        · have hgtv : round.val < j.val := hgt
          have hbit_iff := bit_ne_zero_eq platform row j shift hj hshift
          by_cases hb : PTOP.GuardModel.bit row.val j.val = true
          · have hb' : ((Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize) != 0#usize) = true := by
              rw [hbit_iff, hb]
            obtain ⟨w, hw, cw, _, ew⟩ := coverage_weight_model platform lane j hj
            obtain ⟨q, hq, cq, eq⟩ := from_m31_refines w cw
            obtain ⟨v1, ha, cva, ea⟩ := qm31_add_refines v q cv cq
            refine ⟨v1, ?_, cva, ?_⟩
            · simp only [hgt, ite_true, hb', hw, hq, bind_ok, ha]
            · rw [if_pos ⟨hgtv, hb⟩, ea, map_add, eq, ew]
          · have hb' : ((Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize) != 0#usize) = false := by
              rw [hbit_iff]; cases h : PTOP.GuardModel.bit row.val j.val <;> simp_all
            refine ⟨v, ?_, cv, ?_⟩
            · simp only [hgt, ite_true, hb', Bool.false_eq_true, ite_false]
            · rw [if_neg (fun ⟨_, h⟩ => hb h), add_zero]
        · have hnotgt : ¬ round.val < j.val := hgt
          refine ⟨v, ?_, cv, ?_⟩
          · simp only [hgt, ite_false]
          · rw [if_neg (fun ⟨h, _⟩ => hnotgt h), add_zero]
    have hnext := indexed_usize_progress platform 10 (by decide) j hj
    have hshift1 : (U32.wrapping_sub shift 1#u32).val = 10 - (Usize.wrapping_add j 1#usize).val := by
      rw [PVSourcePort.M31.wrap_sub_val shift 1#u32 (by change 1 ≤ shift.val; omega), hnext]
      change shift.val - 1 = 10 - (j.val + 1); omega
    obtain ⟨out, hout, cout, eout⟩ := ih v1 (Usize.wrapping_add j 1#usize) (U32.wrapping_sub shift 1#u32)
      (by omega) hshift1 cv1
    refine ⟨out, ?_, cout, ?_⟩
    · simp only [coverageLinearModel, hj, ite_true, hv1, bind_ok, hout]
    · rw [eout, ev1, Finset.sum_range_succ']
      simp only [hnext, Nat.add_zero]
      have hsh : ∑ t ∈ Finset.range fuel,
          coverageLinearTerm (issuedEarlyRecord payload alpha) lane.val row.val round.val (j.val + 1 + t) =
          ∑ t ∈ Finset.range fuel,
          coverageLinearTerm (issuedEarlyRecord payload alpha) lane.val row.val round.val (j.val + (t + 1)) := by
        apply Finset.sum_congr rfl; intro t _; ring_nf
      rw [hsh]; abel

theorem coverage_linear_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row round : Usize) :
    ∃ out, prover.guard3.coverage_linear alpha lane row round = ok out ∧ ValueCanonical out ∧
      iota (absQM31 out) = PTOP.GuardModel.semanticLinear (issuedEarlyRecord payload alpha) lane.val row.val round.val := by
  have cz0 : ValueCanonical aspis_core.field.QM31.ZERO := qm31_zero_canon
  obtain ⟨out, ho, co, eo⟩ := coverage_linear_loop_model platform payload alpha ca lane row round
    10 aspis_core.field.QM31.ZERO 0#usize 10#u32 (by change 0 + 10 = 10; rfl) (by change 10 = 10 - 0; rfl) cz0
  refine ⟨out, ?_, co, ?_⟩
  · rw [guard3_coverage_linear_spec platform]; exact ho
  · have hz : iota (absQM31 aspis_core.field.QM31.ZERO) = 0 := by
      simp only [iota, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]; rfl
    rw [eo, hz, zero_add]
    simp only [show (0#usize).val = 0 from rfl, Nat.zero_add]
    unfold PTOP.GuardModel.semanticLinear
    rw [← Fin.sum_univ_eq_sum_range (fun t => coverageLinearTerm (issuedEarlyRecord payload alpha) lane.val row.val round.val t) 10]
    apply Finset.sum_congr rfl
    intro j _
    simp only [coverageLinearTerm, j.isLt, dif_pos]

def polyCanonical (p : CoveragePoly) : Prop := ∀ k, k < 28 → ValueCanonical p[k]!

theorem poly_set_readback (p : CoveragePoly) (i : Usize) (v : K) (k : Nat) (hk : k < 28) :
    (p.set i v)[k]! = if k = i.val then v else p[k]! := by
  by_cases same : k = i.val
  · rw [if_pos same]
    exact Array.getElem!_Nat_set_eq p i k v ⟨same.symm, by
      simpa only [Array.length, Array.property, show (28#usize).val = 28 from rfl] using hk⟩
  · rw [if_neg same]
    exact Array.getElem!_Nat_set_ne p i k v (Ne.symm same)

theorem poly_set_canonical (p : CoveragePoly) (i : Usize) (v : K)
    (cp : polyCanonical p) (cv : ValueCanonical v) : polyCanonical (p.set i v) := by
  intro k hk; rw [poly_set_readback p i v k hk]; split <;> [exact cv; exact cp k hk]

def binomCoeff (a : FieldInstance54.QM31) (b : FieldInstance54.QM31) (d k : Nat) : FieldInstance54.QM31 :=
  if k ≤ d then (Nat.choose d k : FieldInstance54.QM31) * a ^ (d - k) * b ^ k else 0

theorem binom_step_eq (a b : FieldInstance54.QM31) (d k : Nat) :
    binomCoeff a b (d + 1) k = binomCoeff a b d k * a + (if k = 0 then 0 else binomCoeff a b d (k - 1) * b) := by
  unfold binomCoeff
  cases k with
  | zero =>
    simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, pow_zero, mul_one, add_zero, pow_succ]
  | succ k =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    by_cases hk : k + 1 ≤ d
    · have hk1 : k + 1 ≤ d + 1 := by omega
      have hkd : k ≤ d := by omega
      rw [if_pos hk1, if_pos hk, if_pos hkd, Nat.choose_succ_succ, Nat.cast_add]
      have hsub1 : d + 1 - (k + 1) = d - k := by omega
      have hsub2 : d - k = (d - (k + 1)) + 1 := by omega
      rw [hsub1, hsub2, pow_succ, pow_succ]
      ring
    · by_cases hkeq : k = d
      · subst hkeq
        rw [if_pos (le_refl _), if_neg (by omega), if_pos (le_refl _)]
        simp [pow_succ]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        ring

theorem coverage_power_step_model (platform : PlatformWord64)
    (a : K) (ca : ValueCanonical a) (b : aspis_core.field.M31) (cb : CanonM31 b)
    (d : Nat) (hd : d ≤ 26) (fuel : Nat) (k : Usize) (p : CoveragePoly)
    (hfuel : fuel = k.val) (hk : k.val ≤ d + 2) (cp : polyCanonical p)
    (hp : ∀ m, m < 28 → iota (absQM31 p[m]!) =
      if m < k.val then binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) d m
      else binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) (d + 1) m) :
    ∃ out, coveragePowerStepModel a b fuel p k = ok out ∧ polyCanonical out ∧
      ∀ m, m < 28 → iota (absQM31 out[m]!) =
        binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) (d + 1) m := by
  induction fuel generalizing k p with
  | zero =>
    have hk0 : k.val = 0 := by omega
    refine ⟨p, by simp only [coveragePowerStepModel], cp, ?_⟩
    intro m hm
    rw [hp m hm, if_neg (by omega)]
  | succ fuel ih =>
    have hpos : 0 < k.val := by omega
    let k1 := Usize.wrapping_sub k 1#usize
    have hk1v : k1.val = k.val - 1 := by
      rw [I2.wrap_sub_small platform k 1#usize (by change 1 ≤ k.val; omega)]; rfl
    have hk1lt : k1.val < 28 := by omega
    obtain ⟨shifted, hsh, csh, esh⟩ : ∃ shifted,
        (if k1 = 0#usize then ok aspis_core.field.QM31.ZERO else do
          let q ← Array.index_usize p (Usize.wrapping_sub k1 1#usize)
          aspis_core.field.QM31.mul_m31 q b) = ok shifted ∧
        ValueCanonical shifted ∧
        iota (absQM31 shifted) =
          if k1.val = 0 then 0 else binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) d (k1.val - 1) * (b.val : FieldInstance54.QM31) := by
      by_cases hz : k1 = 0#usize
      · have hzv : k1.val = 0 := by rw [hz]; rfl
        have cz0 : ValueCanonical aspis_core.field.QM31.ZERO := qm31_zero_canon
        refine ⟨aspis_core.field.QM31.ZERO, by rw [if_pos hz], cz0, ?_⟩
        rw [if_pos hzv]
        simp only [iota, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
          aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]; rfl
      · have hnz : k1.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
        let k2 := Usize.wrapping_sub k1 1#usize
        have hk2v : k2.val = k1.val - 1 := by
          rw [I2.wrap_sub_small platform k1 1#usize (by change 1 ≤ k1.val; omega)]; rfl
        have hk2lt : k2.val < 28 := by omega
        obtain ⟨sh, hm, cm, em⟩ := qm31_mul_m31_refines p[k2.val]! b (cp k2.val hk2lt) cb
        refine ⟨sh, ?_, cm, ?_⟩
        · rw [if_neg hz, I2.idx_ok29 p k2 hk2lt, bind_ok, hm]
        · rw [if_neg hnz, em, hp k2.val hk2lt, if_pos (by omega), hk2v]
    obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_mul_refines p[k1.val]! a (cp k1.val hk1lt) ca
    obtain ⟨q2, hq2, cq2, eq2⟩ := qm31_add_refines q1 shifted cq1 csh
    let p1 := p.set k1 q2
    have hcell : prover.guard3.coverage_power_cell p a b k1 = ok p1 := by
      rw [guard3_coverage_power_cell_spec, hsh, bind_ok, I2.idx_ok29 p k1 hk1lt, bind_ok,
        hq1, bind_ok, hq2, bind_ok, guard_update_ok p k1 q2 hk1lt]
    have cp1 : polyCanonical p1 := poly_set_canonical p k1 q2 cp cq2
    have hp1 : ∀ m, m < 28 → iota (absQM31 p1[m]!) =
        if m < k1.val then binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) d m
        else binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) (d + 1) m := by
      intro m hm
      rw [poly_set_readback p k1 q2 m hm]
      by_cases hmk : m = k1.val
      · rw [if_pos hmk, if_neg (by omega), eq2, map_add, eq1, map_mul, esh,
          hp k1.val hk1lt, if_pos (by omega), ← hmk, binom_step_eq]
      · rw [if_neg hmk, hp m hm]
        by_cases hmlt : m < k1.val
        · rw [if_pos hmlt, if_pos (by omega)]
        · rw [if_neg hmlt, if_neg (by omega)]
    obtain ⟨out, hout, cout, eout⟩ := ih k1 p1 (by omega) (by omega) cp1 hp1
    refine ⟨out, ?_, cout, eout⟩
    unfold coveragePowerStepModel
    rw [if_pos hpos]
    change (do let p1' ← prover.guard3.coverage_power_cell p a b k1; coveragePowerStepModel a b fuel p1' k1) = ok out
    rw [hcell, bind_ok, hout]

theorem coverage_power_loop_model (platform : PlatformWord64)
    (a : K) (ca : ValueCanonical a) (b : aspis_core.field.M31) (cb : CanonM31 b)
    (exponent : Usize) (hexp : exponent.val ≤ 26)
    (fuel : Nat) (d : Usize) (p : CoveragePoly)
    (hfuel : d.val + fuel = exponent.val) (cp : polyCanonical p)
    (hp : ∀ m, m < 28 → iota (absQM31 p[m]!) =
      binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) d.val m) :
    ∃ out, indexedModel exponent.val (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (fun q i => let k := Usize.wrapping_add i 2#usize; coveragePowerStepModel a b k.val q k)
        fuel p d = ok out ∧ polyCanonical out ∧
      ∀ m, m < 28 → iota (absQM31 out[m]!) =
        binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) exponent.val m := by
  induction fuel generalizing d p with
  | zero =>
    have hdeq : d.val = exponent.val := by omega
    refine ⟨p, by simp only [indexedModel], cp, ?_⟩
    intro m hm; rw [hp m hm, hdeq]
  | succ fuel ih =>
    have hdlt : d.val < exponent.val := by omega
    let k := Usize.wrapping_add d 2#usize
    have hkv : k.val = d.val + 2 := by
      rw [I2.wrap_add_small platform d 2#usize (by change d.val + 2 < 65536; omega)]; rfl
    have hinit : ∀ m, m < 28 → iota (absQM31 p[m]!) =
        if m < k.val then binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) d.val m
        else binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) (d.val + 1) m := by
      intro m hm
      rw [hp m hm]
      by_cases hmk : m < k.val
      · rw [if_pos hmk]
      · rw [if_neg hmk]
        simp only [binomCoeff, show ¬ m ≤ d.val by omega, show ¬ m ≤ d.val + 1 by omega, ite_false]
    obtain ⟨p1, hp1, cp1, ep1⟩ := coverage_power_step_model platform a ca b cb d.val (by omega)
      k.val k p rfl (by omega) cp hinit
    have hnext := indexed_usize_progress platform exponent.val (by omega) d hdlt
    obtain ⟨out, hout, cout, eout⟩ := ih (Usize.wrapping_add d 1#usize) p1 (by omega) cp1
      (fun m hm => by rw [ep1 m hm, hnext])
    refine ⟨out, ?_, cout, eout⟩
    unfold indexedModel
    rw [if_pos hdlt]
    dsimp only
    rw [hp1, bind_ok, hout]

theorem coverage_power_model (platform : PlatformWord64)
    (a : K) (ca : ValueCanonical a) (b : aspis_core.field.M31) (cb : CanonM31 b)
    (exponent : Usize) (hexp : exponent.val ≤ 26) :
    ∃ out, prover.guard3.coverage_power
        ((Array.repeat 28#usize aspis_core.field.QM31.ZERO).set 0#usize aspis_core.field.QM31.ONE)
        a b exponent = ok out ∧ polyCanonical out ∧
      ∀ m, m < 28 → iota (absQM31 out[m]!) =
        binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) exponent.val m := by
  have hrep : ∀ m, m < 28 →
      (Array.repeat 28#usize aspis_core.field.QM31.ZERO)[m]! = aspis_core.field.QM31.ZERO :=
    fun m hm => array_repeat_read 28#usize aspis_core.field.QM31.ZERO m hm
  have cz0 : ValueCanonical aspis_core.field.QM31.ZERO := qm31_zero_canon
  have cp0 : polyCanonical ((Array.repeat 28#usize aspis_core.field.QM31.ZERO).set 0#usize aspis_core.field.QM31.ONE) :=
    poly_set_canonical _ 0#usize aspis_core.field.QM31.ONE (fun m hm => by rw [hrep m hm]; exact cz0) value_one_canonical
  have hp0 : ∀ m, m < 28 →
      iota (absQM31 ((Array.repeat 28#usize aspis_core.field.QM31.ZERO).set 0#usize aspis_core.field.QM31.ONE)[m]!) =
        binomCoeff (iota (absQM31 a)) (b.val : FieldInstance54.QM31) (0#usize).val m := by
    intro m hm
    rw [poly_set_readback _ 0#usize aspis_core.field.QM31.ONE m hm]
    unfold binomCoeff
    by_cases hm0 : m = 0
    · subst hm0; rw [if_pos (by change 0 = 0; rfl), if_pos (by change 0 ≤ 0; omega)]; simp [absQM31_one]
    · rw [if_neg (by change m ≠ 0; exact hm0), if_neg (by change ¬ m ≤ 0; omega), hrep m hm]
      simp only [iota, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]; rfl
  obtain ⟨out, ho, co, eo⟩ := coverage_power_loop_model platform a ca b cb exponent hexp
    exponent.val 0#usize _ (by change 0 + exponent.val = exponent.val; omega) cp0 hp0
  refine ⟨out, ?_, co, eo⟩
  rw [guard3_coverage_power_spec platform _ a b exponent (by omega)]
  exact ho

theorem coverage_round_loop_model (platform : PlatformWord64)
    (poly : CoveragePoly) (cp : polyCanonical poly)
    (scale : K) (cs : ValueCanonical scale)
    (bit i exponent : Usize) (hi : i.val < 10) (hexp : exponent.val ≤ 26)
    (fuel : Nat) (k : Usize) (raw : SemanticCells)
    (hfuel : k.val + fuel = exponent.val + 2) (hk1 : 1 ≤ k.val) (cr : SemanticCanonical raw) :
    ∃ out, indexedModel ((Usize.wrapping_add exponent 1#usize).val + 1)
        (fun x : Usize => x.val) (fun x => Usize.wrapping_add x 1#usize)
        (coverageRoundAction poly scale bit i exponent) fuel raw k = ok out ∧
      SemanticCanonical out ∧
      ∀ c, c < 271 → iota (absQM31 out[c]!) =
        if 1 + 27 * i.val + k.val - 1 ≤ c ∧ c < 1 + 27 * i.val + exponent.val + 1 then
          let m := c - (1 + 27 * i.val) + 1
          iota (absQM31 scale) *
            ((if bit = 0#usize ∧ m ≤ exponent.val then iota (absQM31 poly[m]!) else 0) +
             (if bit = 0#usize then -iota (absQM31 poly[m - 1]!) else iota (absQM31 poly[m - 1]!)))
        else iota (absQM31 raw[c]!) := by
  have he1 : (Usize.wrapping_add exponent 1#usize).val = exponent.val + 1 := by
    rw [I2.wrap_add_small platform exponent 1#usize (by change exponent.val + 1 < 65536; omega)]; rfl
  induction fuel generalizing k raw with
  | zero =>
    refine ⟨raw, by simp only [indexedModel], cr, ?_⟩
    intro c hc; rw [if_neg (by omega)]
  | succ fuel ih =>
    have hkle : k.val < (Usize.wrapping_add exponent 1#usize).val + 1 := by rw [he1]; omega
    have hklt28 : k.val < 28 := by omega
    have cz0 : ValueCanonical aspis_core.field.QM31.ZERO := qm31_zero_canon
    have hz0 : iota (absQM31 aspis_core.field.QM31.ZERO) = 0 := by
      simp only [iota, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO,
        aspis_core.field.CM31.ZERO, aspis_core.field.M31.ZERO]; rfl
    obtain ⟨direct, hd, cd, ed⟩ : ∃ direct,
        (if bit = 0#usize then
          if k ≤ exponent then Array.index_usize poly k else ok aspis_core.field.QM31.ZERO
         else ok aspis_core.field.QM31.ZERO) = ok direct ∧ ValueCanonical direct ∧
        iota (absQM31 direct) =
          if bit = 0#usize ∧ k.val ≤ exponent.val then iota (absQM31 poly[k.val]!) else 0 := by
      by_cases hb : bit = 0#usize
      · by_cases hle : k ≤ exponent
        · have hlev : k.val ≤ exponent.val := hle
          refine ⟨poly[k.val]!, by rw [if_pos hb, if_pos hle, I2.idx_ok29 poly k hklt28], cp k.val hklt28,
            by rw [if_pos ⟨hb, hlev⟩]⟩
        · have hnot : ¬ k.val ≤ exponent.val := hle
          refine ⟨aspis_core.field.QM31.ZERO, by rw [if_pos hb, if_neg hle], cz0,
            by rw [if_neg (fun ⟨_, h⟩ => hnot h), hz0]⟩
      · refine ⟨aspis_core.field.QM31.ZERO, by rw [if_neg hb], cz0,
          by rw [if_neg (fun ⟨h, _⟩ => hb h), hz0]⟩
    let km1 := Usize.wrapping_sub k 1#usize
    have hkm1v : km1.val = k.val - 1 := by
      rw [I2.wrap_sub_small platform k 1#usize (by change 1 ≤ k.val; omega)]; rfl
    have hkm1lt : km1.val < 28 := by omega
    obtain ⟨shifted, hsh, csh, esh⟩ : ∃ shifted,
        (if bit = 0#usize then do
          let q ← Array.index_usize poly km1
          aspis_core.field.QM31.sub aspis_core.field.QM31.ZERO q
         else Array.index_usize poly km1) = ok shifted ∧ ValueCanonical shifted ∧
        iota (absQM31 shifted) =
          if bit = 0#usize then -iota (absQM31 poly[k.val - 1]!) else iota (absQM31 poly[k.val - 1]!) := by
      by_cases hb : bit = 0#usize
      · obtain ⟨sh, hsub, csub, esub⟩ := qm31_sub_refines aspis_core.field.QM31.ZERO poly[km1.val]! cz0 (cp km1.val hkm1lt)
        refine ⟨sh, ?_, csub, ?_⟩
        · rw [if_pos hb, I2.idx_ok29 poly km1 hkm1lt, bind_ok, hsub]
        · rw [if_pos hb, esub, map_sub, hz0, zero_sub, hkm1v]
      · refine ⟨poly[km1.val]!, by rw [if_neg hb, I2.idx_ok29 poly km1 hkm1lt], cp km1.val hkm1lt,
          by rw [if_neg hb, hkm1v]⟩
    obtain ⟨q, hq, cq, eq⟩ := qm31_add_refines direct shifted cd csh
    obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_mul_refines scale q cs cq
    let i2 := Usize.wrapping_mul 27#usize i
    let i3 := Usize.wrapping_add 1#usize i2
    let i4 := Usize.wrapping_add i3 k
    let i5 := Usize.wrapping_sub i4 1#usize
    have hi2v : i2.val = 27 * i.val := by
      rw [I2.wrap_mul_small platform 27#usize i (by change 27 * i.val < 65536; omega)]; rfl
    have hi3v : i3.val = 1 + 27 * i.val := by
      rw [I2.wrap_add_small platform 1#usize i2 (by rw [hi2v]; change 1 + 27 * i.val < 65536; omega), hi2v]; rfl
    have hi4v : i4.val = 1 + 27 * i.val + k.val := by
      rw [I2.wrap_add_small platform i3 k (by rw [hi3v]; omega), hi3v]
    have hi5v : i5.val = 1 + 27 * i.val + k.val - 1 := by
      rw [I2.wrap_sub_small platform i4 1#usize (by rw [hi4v]; change 1 ≤ _; omega), hi4v]; rfl
    have hi5lt : i5.val < 271 := by omega
    let raw1 := raw.set i5 q1
    have hstep : coverageRoundAction poly scale bit i exponent raw k = ok raw1 := by
      unfold coverageRoundAction
      rw [hd, bind_ok, hsh, bind_ok, hq, bind_ok, hq1, bind_ok]
      exact guard_update_ok raw i5 q1 hi5lt
    have hnext : (Usize.wrapping_add k 1#usize).val = k.val + 1 := by
      rw [I2.wrap_add_small platform k 1#usize (by change k.val + 1 < 65536; omega)]; rfl
    obtain ⟨out, hout, cout, eout⟩ := ih (Usize.wrapping_add k 1#usize) raw1 (by omega) (by omega)
      (semantic_set_canonical raw i5 q1 cr cq1)
    refine ⟨out, ?_, cout, ?_⟩
    · simp only [indexedModel, hkle, ite_true, hstep, bind_ok, hout]
    · intro c hc
      rw [eout c hc, hnext]
      by_cases hlater : 1 + 27 * i.val + (k.val + 1) - 1 ≤ c ∧ c < 1 + 27 * i.val + exponent.val + 1
      · rw [if_pos hlater, if_pos (by omega)]
      · rw [if_neg hlater, semantic_set_readback raw i5 q1 c hc]
        by_cases hci : c = i5.val
        · have hm : c - (1 + 27 * i.val) + 1 = k.val := by omega
          rw [if_pos hci, if_pos (by omega), eq1, map_mul, eq, map_add, ed, esh, hm]
        · rw [if_neg hci, if_neg (by omega)]

theorem prod_range_lt_succ {M : Type*} [CommMonoid M] (g : Nat → M) (N i : Nat) (hi : i < N) :
    (∏ k ∈ Finset.range N, if k < i + 1 then g k else 1) =
      (∏ k ∈ Finset.range N, if k < i then g k else 1) * g i := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    by_cases h : i < N
    · rw [ih h, if_neg (by omega : ¬ N < i + 1), if_neg (by omega : ¬ N < i), mul_one, mul_one]
    · have heq : N = i := by omega
      subst heq
      rw [if_pos (by omega : N < N + 1), if_neg (by omega : ¬ N < N), mul_one]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      have hlt : k < N := Finset.mem_range.mp hk
      rw [if_pos (by omega), if_pos hlt]

theorem semanticPrefix_succ {Ch : Type} (c : PTOP.GuardModel.Public Ch) (row i : Nat) (hi : i < 10) :
    PTOP.GuardModel.semanticPrefix c row (i + 1) =
      PTOP.GuardModel.semanticPrefix c row i *
        (if PTOP.GuardModel.bit row i then c.alpha ⟨i, hi⟩ else 1 - c.alpha ⟨i, hi⟩) := by
  unfold PTOP.GuardModel.semanticPrefix
  let g : Nat → FieldInstance54.QM31 := fun k =>
    if hk : k < 10 then (if PTOP.GuardModel.bit row k then c.alpha ⟨k, hk⟩ else 1 - c.alpha ⟨k, hk⟩) else 1
  have h1 : (∏ j : Fin 10, if j.val < i + 1 then
      (if PTOP.GuardModel.bit row j.val then c.alpha j else 1 - c.alpha j) else 1) =
      ∏ k ∈ Finset.range 10, if k < i + 1 then g k else 1 := by
    rw [← Fin.prod_univ_eq_prod_range _ 10]
    apply Finset.prod_congr rfl
    intro j _
    simp only [g, j.isLt, dif_pos]
  have h2 : (∏ j : Fin 10, if j.val < i then
      (if PTOP.GuardModel.bit row j.val then c.alpha j else 1 - c.alpha j) else 1) =
      ∏ k ∈ Finset.range 10, if k < i then g k else 1 := by
    rw [← Fin.prod_univ_eq_prod_range _ 10]
    apply Finset.prod_congr rfl
    intro j _
    simp only [g, j.isLt, dif_pos]
  rw [h1, h2, prod_range_lt_succ g 10 i hi]
  simp only [g, hi, dif_pos]

theorem coverage_mg_loop_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row exponent : Usize) (tower : K)
    (hl : 16 ≤ lane.val ∧ lane.val ≤ 27 ∧ lane.val ≠ 26)
    (hr : row.val < 1024)
    (hexp : exponent.val = PTOP.GuardModel.exponent lane.val)
    (ct : ValueCanonical tower)
    (et : iota (absQM31 tower) = PTOP.GuardModel.semanticTower lane.val)
    (fuel : Nat) (raw : SemanticCells) (pref : K) (i : Usize) (shift : U32)
    (hfuel : i.val + fuel = 10) (hshift : shift.val = 10 - i.val)
    (cr : SemanticCanonical raw) (cpref : ValueCanonical pref)
    (epref : iota (absQM31 pref) = PTOP.GuardModel.semanticPrefix (issuedEarlyRecord payload alpha) row.val i.val)
    (hraw : ∀ c : Fin 271, iota (absQM31 raw[c.val]!) =
      if c.val < 1 + 27 * i.val then
        PTOP.GuardModel.semantics (issuedEarlyRecord payload alpha) lane.val row.val c
      else 0) :
    ∃ out, coverageMGModel alpha lane row exponent tower fuel raw pref i shift = ok out ∧
      SemanticCanonical out ∧
      ∀ c : Fin 271, iota (absQM31 out[c.val]!) =
        PTOP.GuardModel.semantics (issuedEarlyRecord payload alpha) lane.val row.val c := by
  have hexple : exponent.val ≤ 26 := by
    rw [hexp]; unfold PTOP.GuardModel.exponent
    split
    · omega
    · have : lane.val - 16 < 10 := by omega
      interval_cases (lane.val - 16) <;> decide
  induction fuel generalizing raw pref i shift with
  | zero =>
    have hi10 : i.val = 10 := by omega
    refine ⟨raw, by simp only [coverageMGModel], cr, ?_⟩
    intro c
    rw [hraw c, if_pos (by have := c.isLt; omega)]
  | succ fuel ih =>
    have hilt : i.val < 10 := by omega
    obtain ⟨q, hq, cq, eq⟩ := coverage_linear_model platform payload alpha ca lane row i
    obtain ⟨m, hm, cm, _, em⟩ := coverage_weight_model platform lane i hilt
    obtain ⟨poly, hpoly, cpoly, epoly⟩ := coverage_power_model platform q cq m cm exponent hexple
    obtain ⟨poly1, hpoly1, cpoly1, epoly1⟩ : ∃ poly1,
        (if lane = 27#usize then do
          let constant ← aspis_core.field.QM31.add poly[0]! aspis_core.field.QM31.ONE
          ok (poly.set 0#usize constant)
         else ok poly) = ok poly1 ∧ polyCanonical poly1 ∧
        ∀ k, k < 28 → iota (absQM31 poly1[k]!) =
          PTOP.GuardModel.polyCoefficient (issuedEarlyRecord payload alpha) lane.val row.val i.val k := by
      have h27iff : lane = 27#usize ↔ lane.val = 27 := by
        constructor
        · intro h; rw [h]; rfl
        · intro h; apply UScalar.eq_of_val_eq; exact h
      by_cases h27 : lane = 27#usize
      · obtain ⟨c1, hc1, cc1, ec1⟩ := qm31_add_refines poly[0]! aspis_core.field.QM31.ONE (cpoly 0 (by decide)) value_one_canonical
        refine ⟨poly.set 0#usize c1, by simp only [h27, ite_true, hc1, bind_ok],
          poly_set_canonical poly 0#usize c1 cpoly cc1, ?_⟩
        intro k hk
        rw [poly_set_readback poly 0#usize c1 k hk]
        unfold PTOP.GuardModel.polyCoefficient
        by_cases hk0 : k = 0
        · subst hk0
          rw [if_pos (by change 0 = 0; rfl), ec1, map_add, epoly 0 (by decide), absQM31_one, map_one]
          rw [show (if lane.val = 27 ∧ 0 = 0 then (1 : FieldInstance54.QM31) else 0) = 1 from
            if_pos ⟨h27iff.mp h27, rfl⟩]
          simp only [binomCoeff, hexp, eq, em]
        · rw [if_neg (by change k ≠ 0; exact hk0), epoly k hk]
          rw [show (if lane.val = 27 ∧ k = 0 then (1 : FieldInstance54.QM31) else 0) = 0 from
            if_neg (fun ⟨_, h⟩ => hk0 h), add_zero]
          simp only [binomCoeff, hexp, eq, em]
      · refine ⟨poly, by rw [if_neg h27], cpoly, ?_⟩
        intro k hk
        unfold PTOP.GuardModel.polyCoefficient
        rw [show (if lane.val = 27 ∧ k = 0 then (1 : FieldInstance54.QM31) else 0) = 0 from
          if_neg (fun ⟨h, _⟩ => h27 (h27iff.mpr h)), add_zero, epoly k hk]
        simp only [binomCoeff, hexp, eq, em]
    let bit := Usize.wrapping_shr row (U32.wrapping_sub shift 1#u32) &&& 1#usize
    have hbit_val : bit.val = row.val / 2 ^ (9 - i.val) % 2 := coverage_at_bit platform row i shift hilt hshift
    have hbit0 : bit = 0#usize ↔ PTOP.GuardModel.bit row.val i.val = false := by
      rw [bit_eq_decide_div]
      constructor
      · intro h; have hv : bit.val = 0 := by rw [h]; rfl
        rw [hbit_val] at hv; simp [hv]
      · intro h; apply UScalar.eq_of_val_eq; rw [hbit_val]
        simpa using h
    obtain ⟨coeff, hcoeff, ccoeff, ecoeff⟩ := qm31_mul_refines pref tower cpref ct
    have he1 : (Usize.wrapping_add exponent 1#usize).val = exponent.val + 1 := by
      rw [I2.wrap_add_small platform exponent 1#usize (by change exponent.val + 1 < 65536; omega)]; rfl
    obtain ⟨raw1, hraw1, craw1, eraw1⟩ := coverage_round_loop_model platform poly1 cpoly1 coeff ccoeff
      bit i exponent hilt hexple (Usize.wrapping_add exponent 1#usize).val 1#usize raw
      (by rw [he1]; change 1 + (exponent.val + 1) = exponent.val + 2; omega)
      (by change 1 ≤ 1; omega) cr
    have hround_eq : prover.guard3.coverage_round raw poly1 coeff bit i exponent = ok raw1 := by
      rw [guard3_coverage_round_spec platform raw poly1 coeff bit i exponent (by omega)]
      exact hraw1
    have calpha_i : ValueCanonical alpha[i.val]! := by rw [Array.getElem!_Nat_eq]; exact ca i.val hilt
    obtain ⟨fac, hfac, cfac, efac⟩ : ∃ fac,
        (if bit = 0#usize then aspis_core.field.QM31.sub aspis_core.field.QM31.ONE alpha[i.val]!
         else ok alpha[i.val]!) = ok fac ∧ ValueCanonical fac ∧
        iota (absQM31 fac) =
          if PTOP.GuardModel.bit row.val i.val then
            (issuedEarlyRecord payload alpha).alpha ⟨i.val, hilt⟩
          else 1 - (issuedEarlyRecord payload alpha).alpha ⟨i.val, hilt⟩ := by
      by_cases hb : bit = 0#usize
      · obtain ⟨f, hf, cf, ef⟩ := qm31_sub_refines aspis_core.field.QM31.ONE alpha[i.val]! value_one_canonical calpha_i
        refine ⟨f, by rw [if_pos hb, hf], cf, ?_⟩
        simp only [hbit0.mp hb, Bool.false_eq_true, ite_false, ef, map_sub, absQM31_one, map_one, Array.getElem!_Nat_eq]
        rfl
      · have hbt : PTOP.GuardModel.bit row.val i.val = true := by
          cases h : PTOP.GuardModel.bit row.val i.val
          · exact absurd (hbit0.mpr h) hb
          · rfl
        refine ⟨alpha[i.val]!, by rw [if_neg hb], calpha_i, by simp only [hbt, ite_true, Array.getElem!_Nat_eq]; rfl⟩
    obtain ⟨pref1, hpref1, cpref1, epref1⟩ := qm31_mul_refines pref fac cpref cfac
    have hact : coverageMGAction alpha lane row exponent tower raw pref i shift = ok (raw1, pref1) := by
      unfold coverageMGAction
      rw [hq, bind_ok, hm, bind_ok, hpoly, bind_ok, hpoly1, bind_ok, hcoeff, bind_ok,
        hround_eq, bind_ok, hfac, bind_ok, hpref1, bind_ok]
    have hnext := indexed_usize_progress platform 10 (by decide) i hilt
    have hshift1 : (U32.wrapping_sub shift 1#u32).val = 10 - (Usize.wrapping_add i 1#usize).val := by
      rw [PVSourcePort.M31.wrap_sub_val shift 1#u32 (by change 1 ≤ shift.val; omega), hnext]
      change shift.val - 1 = 10 - (i.val + 1); omega
    have epref1' : iota (absQM31 pref1) =
        PTOP.GuardModel.semanticPrefix (issuedEarlyRecord payload alpha) row.val (Usize.wrapping_add i 1#usize).val := by
      rw [epref1, map_mul, epref, efac, hnext, semanticPrefix_succ (issuedEarlyRecord payload alpha) row.val i.val hilt]
    have hraw1' : ∀ c : Fin 271, iota (absQM31 raw1[c.val]!) =
        if c.val < 1 + 27 * (Usize.wrapping_add i 1#usize).val then
          PTOP.GuardModel.semantics (issuedEarlyRecord payload alpha) lane.val row.val c
        else 0 := by
      intro c
      rw [eraw1 c.val c.isLt, hnext, show (1#usize).val = 1 from rfl]
      by_cases hprev : c.val < 1 + 27 * i.val
      · rw [if_neg (by omega), hraw c, if_pos hprev, if_pos (by omega)]
      · by_cases hcurr : c.val < 1 + 27 * (i.val + 1)
        · rw [if_pos hcurr]
          have hc0 : c.val ≠ 0 := by omega
          have hdiv : (c.val - 1) / 27 = i.val := by omega
          have hmod : (c.val - 1) % 27 + 1 = c.val - (1 + 27 * i.val) + 1 := by omega
          unfold PTOP.GuardModel.semantics
          rw [if_neg (by omega : lane.val ≠ 28), if_neg hc0]
          dsimp only
          rw [hdiv, hmod]
          by_cases hin : 1 + 27 * i.val + 1 - 1 ≤ c.val ∧ c.val < 1 + 27 * i.val + exponent.val + 1
          · rw [if_pos hin, ecoeff, map_mul, epref, et]
            have hmlt : c.val - (1 + 27 * i.val) + 1 < 28 := by omega
            have hmm1 : c.val - (1 + 27 * i.val) + 1 - 1 < 28 := by omega
            rw [epoly1 _ hmlt, epoly1 _ hmm1]
            by_cases hb : bit = 0#usize
            · have hbf := hbit0.mp hb
              simp only [hb, hbf, Bool.false_eq_true, ite_true, ite_false, true_and]
              by_cases hmle : c.val - (1 + 27 * i.val) + 1 ≤ exponent.val
              · rw [if_pos hmle]
              · rw [if_neg hmle]
                have hpz : PTOP.GuardModel.polyCoefficient (issuedEarlyRecord payload alpha)
                    lane.val row.val i.val (c.val - (1 + 27 * i.val) + 1) = 0 := by
                  unfold PTOP.GuardModel.polyCoefficient
                  rw [if_neg (by omega), if_neg (by omega), add_zero]
                rw [hpz]
            · have hbt : PTOP.GuardModel.bit row.val i.val = true := by
                cases h : PTOP.GuardModel.bit row.val i.val
                · exact absurd (hbit0.mpr h) hb
                · rfl
              simp only [hb, hbt, ite_true, ite_false, false_and]
          · rw [if_neg hin, hraw c, if_neg hprev]
            have hmgt : exponent.val + 1 < c.val - (1 + 27 * i.val) + 1 := by omega
            have hp1 : PTOP.GuardModel.polyCoefficient (issuedEarlyRecord payload alpha)
                lane.val row.val i.val (c.val - (1 + 27 * i.val) + 1) = 0 := by
              unfold PTOP.GuardModel.polyCoefficient
              rw [if_neg (by omega), if_neg (by omega), add_zero]
            have hp2 : PTOP.GuardModel.polyCoefficient (issuedEarlyRecord payload alpha)
                lane.val row.val i.val (c.val - (1 + 27 * i.val) + 1 - 1) = 0 := by
              unfold PTOP.GuardModel.polyCoefficient
              rw [if_neg (by omega), if_neg (by omega), add_zero]
            rw [hp1, hp2]
            cases PTOP.GuardModel.bit row.val i.val <;> simp
        · rw [if_neg (by omega), if_neg hcurr, hraw c, if_neg hprev]
    obtain ⟨out, hout, cout, eout⟩ := ih raw1 pref1 (Usize.wrapping_add i 1#usize)
      (U32.wrapping_sub shift 1#u32) (by omega) hshift1 craw1 cpref1 epref1' hraw1'
    refine ⟨out, ?_, cout, eout⟩
    simp only [coverageMGModel, hilt, ite_true, hact, bind_ok]
    dsimp! only
    exact hout

theorem coverage_mg_semantics_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row : Usize)
    (hl : 16 ≤ lane.val ∧ lane.val ≤ 27 ∧ lane.val ≠ 26) (hr : row.val < 1024) :
    ∃ out, coverageMGStart (Array.repeat 271#usize aspis_core.field.QM31.ZERO) alpha lane row = ok out ∧
      SemanticCanonical out ∧
      ∀ c : Fin 271, iota (absQM31 out[c.val]!) =
        PTOP.GuardModel.semantics (issuedEarlyRecord payload alpha) lane.val row.val c := by
  have h27iff : lane = 27#usize ↔ lane.val = 27 := by
    constructor
    · intro h; rw [h]; rfl
    · intro h; apply UScalar.eq_of_val_eq; exact h
  obtain ⟨exp, hexp, eexp⟩ : ∃ exp : Usize,
      (if lane = 27#usize then ok 26#usize else
        Array.index_usize (Array.make 10#usize [1#usize,3#usize,5#usize,7#usize,9#usize,
          11#usize,15#usize,17#usize,19#usize,21#usize]) (Usize.wrapping_sub lane 16#usize)) = ok exp ∧
      exp.val = PTOP.GuardModel.exponent lane.val := by
    by_cases h27 : lane = 27#usize
    · refine ⟨26#usize, by rw [if_pos h27], ?_⟩
      unfold PTOP.GuardModel.exponent; rw [if_pos (h27iff.mp h27)]; rfl
    · have hne27 : lane.val ≠ 27 := fun h => h27 (h27iff.mpr h)
      have hlt : lane.val < 26 := by omega
      have hsub : (Usize.wrapping_sub lane 16#usize).val = lane.val - 16 := by
        rw [I2.wrap_sub_small platform lane 16#usize (by change 16 ≤ lane.val; omega)]; rfl
      have hlt10 : (Usize.wrapping_sub lane 16#usize).val < 10 := by omega
      let arr := Array.make 10#usize [1#usize,3#usize,5#usize,7#usize,9#usize,
        11#usize,15#usize,17#usize,19#usize,21#usize]
      refine ⟨arr[(Usize.wrapping_sub lane 16#usize).val]!,
        by rw [if_neg h27, I2.idx_ok29 arr _ hlt10], ?_⟩
      unfold PTOP.GuardModel.exponent
      rw [if_neg hne27, hsub]
      have hidx : lane.val - 16 < 10 := by omega
      interval_cases (lane.val - 16) <;> rfl
  obtain ⟨tw, htw, ctw, etw⟩ : ∃ tw : K,
      (if lane = 27#usize then ok aspis_core.field.QM31.ONE else do
        let beta ← Usize.wrapping_sub lane 16#usize % 4#usize
        aspis_core.state_only_hiding.state_only_mask_tower_basis beta) = ok tw ∧
      ValueCanonical tw ∧ iota (absQM31 tw) = PTOP.GuardModel.semanticTower lane.val := by
    by_cases h27 : lane = 27#usize
    · refine ⟨aspis_core.field.QM31.ONE, by rw [if_pos h27], value_one_canonical, ?_⟩
      unfold PTOP.GuardModel.semanticTower; rw [if_pos (h27iff.mp h27), absQM31_one, map_one]
    · have hne27 : lane.val ≠ 27 := fun h => h27 (h27iff.mpr h)
      have hsub : (Usize.wrapping_sub lane 16#usize).val = lane.val - 16 := by
        rw [I2.wrap_sub_small platform lane 16#usize (by change 16 ≤ lane.val; omega)]; rfl
      obtain ⟨beta, hbeta, ebeta⟩ := query_spec_result
        (UScalar.rem_spec (Usize.wrapping_sub lane 16#usize) (y := 4#usize) (by decide))
      have ebeta' : beta.val = (lane.val - 16) % 4 := by
        rw [ebeta, hsub]; rfl
      let s : Fin 4 := ⟨(lane.val - 16) % 4, Nat.mod_lt _ (by decide)⟩
      obtain ⟨hbt, cbt, ebt⟩ := coverage_tower_model s
      have hbeq : beta = Usize.ofNatCore s.val (by have := s.isLt; scalar_tac) :=
        UScalar.eq_of_val_eq ebeta'
      refine ⟨coverageTowerNative s, ?_, cbt, ?_⟩
      · rw [if_neg h27, hbeta, bind_ok, hbeq]
        simpa only [coverageTowerNative] using hbt
      · unfold PTOP.GuardModel.semanticTower
        rw [if_neg hne27, ebt]
  have hexple : exp.val ≤ 26 := by
    rw [eexp]; unfold PTOP.GuardModel.exponent
    split
    · omega
    · have : lane.val - 16 < 10 := by omega
      interval_cases (lane.val - 16) <;> decide
  obtain ⟨init, hinit, cinit, einit⟩ := coverage_initial_model platform lane row exp hexple
  obtain ⟨val0, hval0, cval0, eval0⟩ := qm31_mul_refines init tw cinit ctw
  have hrep : ∀ c, c < 271 →
      (Array.repeat 271#usize aspis_core.field.QM31.ZERO)[c]! = aspis_core.field.QM31.ZERO :=
    fun c hc => array_repeat_read 271#usize aspis_core.field.QM31.ZERO c hc
  have cz0 : ValueCanonical aspis_core.field.QM31.ZERO := qm31_zero_canon
  obtain ⟨raw0, hraw0_def⟩ : ∃ raw0 : SemanticCells,
      raw0 = (Array.repeat 271#usize aspis_core.field.QM31.ZERO).set 0#usize val0 := ⟨_, rfl⟩
  have craw0 : SemanticCanonical raw0 := by
    rw [hraw0_def]
    exact semantic_set_canonical _ 0#usize val0 (fun c hc => by rw [hrep c hc]; exact cz0) cval0
  have hraw0 : ∀ c : Fin 271, iota (absQM31 raw0[c.val]!) =
      if c.val < 1 + 27 * (0#usize).val then
        PTOP.GuardModel.semantics (issuedEarlyRecord payload alpha) lane.val row.val c
      else 0 := by
    intro c
    rw [hraw0_def, semantic_set_readback _ 0#usize val0 c.val c.isLt]
    by_cases hc0 : c.val = 0
    · rw [if_pos (by change c.val = 0; exact hc0), if_pos (by change c.val < 1; omega), eval0, map_mul, einit, eexp, etw]
      unfold PTOP.GuardModel.semantics
      rw [if_neg (by omega : lane.val ≠ 28), if_pos hc0]
    · rw [if_neg (by change c.val ≠ 0; exact hc0), if_neg (by change ¬ c.val < 1; omega), hrep c.val c.isLt]
      simp only [iota, absQM31, absCM31, absM31, aspis_core.field.QM31.ZERO, aspis_core.field.M31.ZERO]; rfl
  have epref0 : iota (absQM31 aspis_core.field.QM31.ONE) =
      PTOP.GuardModel.semanticPrefix (issuedEarlyRecord payload alpha) row.val (0#usize).val := by
    unfold PTOP.GuardModel.semanticPrefix
    simp [absQM31_one]
  obtain ⟨out, hout, cout, eout⟩ := coverage_mg_loop_model platform payload alpha ca lane row exp tw
    hl hr eexp ctw etw 10 raw0 aspis_core.field.QM31.ONE 0#usize 10#u32
    (by simp only [show (0#usize).val = 0 from rfl])
    (by simp only [show (10#u32).val = 10 from rfl, show (0#usize).val = 0 from rfl])
    craw0 value_one_canonical epref0 hraw0
  refine ⟨out, ?_, cout, eout⟩
  unfold coverageMGStart
  simp only [hexp, htw, hinit, hval0, bind_ok, ← hraw0_def, hout]

theorem coverage_semantics_model {Ch : Type} (platform : PlatformWord64)
    (payload : PTOP.GuardModel.Public Ch) (alpha : Array K 10#usize)
    (ca : ValuePointCanonical alpha) (lane row : Usize)
    (hl : 16 ≤ lane.val ∧ lane.val ≤ 28 ∧ lane.val ≠ 26) (hr : row.val < 1024) :
    ∃ out, coverageSemanticsModel (Array.repeat 271#usize aspis_core.field.QM31.ZERO) alpha lane row = ok out ∧
      SemanticCanonical out ∧
      ∀ c : Fin 271, iota (absQM31 out[c.val]!) =
        PTOP.GuardModel.semantics (issuedEarlyRecord payload alpha) lane.val row.val c := by
  unfold coverageSemanticsModel
  by_cases h28 : lane = 28#usize
  · have h28v : lane.val = 28 := by rw [h28]; rfl
    obtain ⟨out, ho, co, eo⟩ := coverage_d_semantics_model platform (issuedEarlyRecord payload alpha) row
    refine ⟨out, ?_, co, ?_⟩
    · rw [if_pos h28]
      rw [guard3_coverage_d_spec platform] at ho
      exact ho
    · intro c; rw [h28v]; exact eo c
  · have hlt28 : lane.val ≤ 27 := by
      have : lane.val ≠ 28 := fun h => h28 (UScalar.eq_of_val_eq h)
      omega
    rw [if_neg h28]
    exact coverage_mg_semantics_model platform payload alpha ca lane row ⟨hl.1, hlt28, hl.2.2⟩ hr

#print axioms coverage_mg_semantics_model
#print axioms coverage_semantics_model
end PTOP.R2L.C
end
