import R2LBridge5Queries
import SatNativeDomain
import PlatformWord

/-! Exact fibre-point value bridge at `pin3`:
under `StdU32ReverseBits` and `PlatformWord64`, the emitted
`aspis_core.r0.domain.fibre_point` used by `issuedTraceRecord` /
`issuedGuardRecord2` decodes to `PTOP.Satisfier.Native.queryPoint`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PTOP.QuickPin3

open Aeneas Aeneas.Std Result ProverAspis PVQM31 PTOP.R2L PTOP.R2L.C PTOP.Satisfier
open AspisV8R15.ExactTowerBase
open scoped BigOperators

attribute [local instance] Classical.propDecidable
attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless

def rev32 (n : Nat) : Nat :=
  ∑ i : Fin 32, if n.testBit i.val then 2 ^ (31 - i.val) else 0

/-- Standard library behavioral specification for Rust `u32::reverse_bits`. -/
def StdU32ReverseBits : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = ok y ∧ y.val = rev32 x.val

theorem StdU32ReverseBits.toTotal (h : StdU32ReverseBits) : ReverseBitsTotal :=
  fun x => let ⟨y, hy, _⟩ := h x; ⟨y, hy⟩

private theorem rev32_low14_lt (n : Nat) :
    (∑ i : Fin 14, if n.testBit (18 + i.val) then 2 ^ (13 - i.val) else 0) < 2 ^ 14 := by
  have hle : (∑ i : Fin 14, if n.testBit (18 + i.val) then 2 ^ (13 - i.val) else 0) ≤
      ∑ i : Fin 14, 2 ^ (13 - i.val) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 14, 2 ^ (13 - i.val)) = 2 ^ 14 - 1 := by decide
  omega

theorem rev32_div_pow14 (n : Nat) : rev32 n / 2 ^ 14 = Native.rev18 n := by
  have hsplit : rev32 n =
      (∑ i : Fin 18, if n.testBit i.val then 2 ^ (31 - i.val) else 0) +
      (∑ i : Fin 14, if n.testBit (18 + i.val) then 2 ^ (13 - i.val) else 0) := by
    unfold rev32
    rw [Fin.sum_univ_add (a := 18) (b := 14) (f := fun i : Fin 32 => if n.testBit i.val then 2 ^ (31 - i.val) else 0)]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => by
      change (if n.testBit (18 + i.val) then 2 ^ (31 - (18 + i.val)) else 0) = _
      rw [show 31 - (18 + i.val) = 13 - i.val by omega])
  have hhi : (∑ i : Fin 18, if n.testBit i.val then 2 ^ (31 - i.val) else 0) =
      2 ^ 14 * Native.rev18 n := by
    unfold Native.rev18
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · have hpow : 31 - i.val = 14 + (17 - i.val) := by omega
      rw [hpow, pow_add]
    · simp
  rw [hsplit, hhi, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (rev32_low14_lt n), add_zero]

theorem cm31_pow_loop_refines (exp : U64) (base acc : aspis_core.field.CM31)
    (cb : CanonCM31 base) (ca : CanonCM31 acc) :
    ∃ out, aspis_core.field.CM31.pow_loop exp base acc = ok out ∧
      CanonCM31 out ∧ absCM31 out = absCM31 acc * (absCM31 base) ^ exp.val := by
  generalize hn : exp.val = n
  induction n using Nat.strong_induction_on generalizing exp base acc with
  | h n ih =>
    by_cases positive : 0 < exp.val
    · have hgt : exp > 0#u64 := by scalar_tac
      obtain ⟨next, he, cn, hnext_val⟩ : ∃ next,
          (if (exp &&& 1#u64) = 1#u64 then aspis_core.field.CM31.mul acc base else ok acc) = ok next ∧
          CanonCM31 next ∧
          absCM31 next = if exp.val % 2 = 1 then absCM31 acc * absCM31 base else absCM31 acc := by
        by_cases odd : exp.val % 2 = 1
        · obtain ⟨out, ho, co, hval⟩ := cm31_mul_refines acc base ca cb
          exact ⟨out, by rw [if_pos ((weight_power_low_bit exp).mpr odd), ho], co,
            by rw [if_pos odd, hval]⟩
        · exact ⟨acc, by rw [if_neg (fun h => odd ((weight_power_low_bit exp).mp h))], ca,
            by rw [if_neg odd]⟩
      obtain ⟨square, hs, cs, hsq_val⟩ := cm31_square_refines base cb
      let half := U64.wrapping_shr exp 1#u32
      have hv : half.val = exp.val / 2 := weight_power_shift exp
      have less : half.val < n := by rw [hv]; omega
      obtain ⟨out, ho, co, hout_val⟩ := ih half.val less half square next cs cn rfl
      refine ⟨out, ?_, co, ?_⟩
      · unfold aspis_core.field.CM31.pow_loop at ho ⊢
        rw [loop]
        simpa only [aspis_core.field.CM31.pow_loop.body, hgt, ite_true, lift, bind_ok, he, hs, half] using ho
      · rw [hout_val, hnext_val, hsq_val, hv, ← pow_mul]
        by_cases odd : exp.val % 2 = 1
        · rw [if_pos odd, mul_assoc, ← pow_succ']
          congr 2; omega
        · rw [if_neg odd]
          congr 2; omega
    · have hnot : ¬ exp > 0#u64 := by scalar_tac
      have hzero : exp.val = 0 := by omega
      refine ⟨acc, ?_, ca, by rw [← hn, hzero, pow_zero, mul_one]⟩
      unfold aspis_core.field.CM31.pow_loop
      rw [loop]
      simp only [aspis_core.field.CM31.pow_loop.body, hnot, ite_false, bind_ok]

theorem cm31_pow_refines (base : aspis_core.field.CM31) (exp : U64) (cb : CanonCM31 base) :
    ∃ out, aspis_core.field.CM31.pow base exp = ok out ∧
      CanonCM31 out ∧ absCM31 out = (absCM31 base) ^ exp.val := by
  obtain ⟨out, ho, co, hval⟩ := cm31_pow_loop_refines exp base aspis_core.field.CM31.ONE cb cm31_one_canon
  refine ⟨out, ho, co, ?_⟩
  rw [hval]
  have hone : absCM31 aspis_core.field.CM31.ONE = 1 := by
    ext <;> simp [absCM31, absM31, aspis_core.field.CM31.ONE, aspis_core.field.M31.ONE,
      aspis_core.field.M31.ZERO]
  rw [hone, one_mul]

theorem qm31_codefield_from_m31_refines (v : aspis_core.field.M31) (hv : CanonM31 v) :
    ∃ out, aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 v = ok out ∧
      CanonQM31 out ∧ iota (absQM31 out) = FieldInstanceVb.embed (absM31 v) := by
  have hPval : aspis_core.field.P.val = 2147483647 := by
    unfold aspis_core.field.P; rfl
  have hlt : v.val < aspis_core.field.P.val := by rw [hPval]; exact hv
  have hne : (aspis_core.field.P.val != 0) = true := by rw [hPval]; decide
  have hm : (v % aspis_core.field.P) = ok v := by
    simp only [HMod.hMod, UScalar.rem, hne, ite_true, Result.ok.injEq]
    apply UScalar.eq_of_val_eq
    change (v.bv.umod aspis_core.field.P.bv).toNat = v.val
    exact (BitVec.toNat_umod (x := v.bv) (y := aspis_core.field.P.bv)).trans (Nat.mod_eq_of_lt hlt)
  have hccm : CanonCM31 { a := v, b := aspis_core.field.M31.ZERO } := ⟨hv, m31_zero_canon⟩
  obtain ⟨q, hq, cq, hq_val⟩ := qm31_from_cm31_refines { a := v, b := aspis_core.field.M31.ZERO } hccm
  refine ⟨q, ?_, cq, ?_⟩
  · simp only [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
      aspis_core.field.CM31.from_m31, hm, bind_ok, hq]
  · change absQM31 q = FieldInstanceVb.embed (absM31 v)
    rw [hq_val]
    have hcm : absCM31 { a := v, b := aspis_core.field.M31.ZERO } =
        algebraMap FieldInstance54.M31 FieldInstance54.CM31 (absM31 v) := by
      ext <;> simp [absCM31, absM31, aspis_core.field.M31.ZERO]
    change algebraMap FieldInstance54.CM31 FieldInstance54.QM31 _ =
      algebraMap FieldInstance54.CM31 FieldInstance54.QM31 (algebraMap FieldInstance54.M31 FieldInstance54.CM31 (absM31 v))
    rw [hcm]

private theorem rev18_lt (n : Nat) : Native.rev18 n < 2 ^ 18 := by
  unfold Native.rev18
  have hle : (∑ i : Fin 18, if n.testBit i.val then 2 ^ (17 - i.val) else 0) ≤
      ∑ i : Fin 18, 2 ^ (17 - i.val) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs
    · exact le_refl _
    · exact Nat.zero_le _
  have hsum : (∑ i : Fin 18, 2 ^ (17 - i.val)) = 2 ^ 18 - 1 := by decide
  omega

private theorem u64_lin_4096 (x : U64) (hx : x.val < 2 ^ 18) :
    (U64.wrapping_add 1024#u64 (U64.wrapping_mul 4096#u64 x)).val = 1024 + 4096 * x.val := by
  have h4096 : (4096#u64).val = 4096 := rfl
  have h1024 : (1024#u64).val = 1024 := rfl
  have hmul : (U64.wrapping_mul 4096#u64 x).val = 4096 * x.val := by
    change ((4096#u64).val * x.val) % 2 ^ 64 = _
    rw [h4096]
    exact Nat.mod_eq_of_lt (by omega)
  change ((1024#u64).val + (U64.wrapping_mul 4096#u64 x).val) % 2 ^ 64 = _
  rw [h1024, hmul]
  exact Nat.mod_eq_of_lt (by omega)

theorem fibrePointOf_eq_queryPoint (_platform : I1.PlatformWord64)
    (hRevSpec : StdU32ReverseBits) (hRev : ReverseBitsTotal)
    (queries : Array U32 22#usize) (q : Fin 22) :
    iota (absQM31 (fibrePointOf hRev queries q).x) =
      (Native.queryPoint (queries.val[q.val]!).val).1 ∧
    iota (absQM31 (fibrePointOf hRev queries q).y) =
      (Native.queryPoint (queries.val[q.val]!).val).2 := by
  let u32 : U32 := queries.val[q.val]!
  let u : Usize := UScalar.cast .Usize u32
  have hu_val : u.val = u32.val := PlatformWord.cast_u32_to_usize_val u32
  have hcast_u32 : UScalar.cast .U32 u = u32 := by
    apply UScalar.eq_of_val_eq
    have hlt : u.val < 2 ^ UScalarTy.U32.numBits := by
      rw [hu_val]; exact u32.hBounds
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 u hlt, hu_val]
  obtain ⟨rev, hrev, hrev_val⟩ := hRevSpec u32
  have hrev_u : core.num.U32.reverse_bits (UScalar.cast .U32 u) = ok rev := by
    rw [hcast_u32]; exact hrev
  have hrev_usize : (UScalar.cast .Usize rev).val = rev.val :=
    PlatformWord.cast_u32_to_usize_val rev
  have hshr_val : (Usize.wrapping_shr (UScalar.cast .Usize rev) 14#u32).val = Native.rev18 u32.val := by
    rw [PlatformWord.usize_wrapping_shr_val _ 14#u32 (by decide)]
    change (UScalar.cast .Usize rev).val / 2 ^ 14 = _
    rw [hrev_usize, hrev_val, rev32_div_pow14]
  let exp : U64 := U64.wrapping_add 1024#u64
    (U64.wrapping_mul 4096#u64 (UScalar.cast .U64 (Usize.wrapping_shr (UScalar.cast .Usize rev) 14#u32)))
  have hexp_val : exp.val = 1024 + 4096 * Native.rev18 u32.val := by
    have hrlt : Native.rev18 u32.val < 2 ^ 18 := rev18_lt u32.val
    have hc64 : (UScalar.cast .U64 (Usize.wrapping_shr (UScalar.cast .Usize rev) 14#u32)).val =
        Native.rev18 u32.val := by
      rw [PlatformWord.cast_usize_to_u64_val, hshr_val]
    simpa [exp, hc64] using u64_lin_4096 (UScalar.cast .U64 (Usize.wrapping_shr (UScalar.cast .Usize rev) 14#u32)) (by omega)
  have hg : CanonCM31 { a := 2#u32, b := 1268011823#u32 } := by
    constructor <;> (change _ < 2147483647; decide)
  obtain ⟨val, hval, cval, hval_eq⟩ := cm31_pow_refines { a := 2#u32, b := 1268011823#u32 } exp hg
  obtain ⟨px, hpx, _, hpx_eq⟩ := qm31_codefield_from_m31_refines val.a cval.1
  obtain ⟨py, hpy, _, hpy_eq⟩ := qm31_codefield_from_m31_refines val.b cval.2
  have hfp : aspis_core.r0.domain.fibre_point aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField u =
      ok { x := px, y := py } := by
    simp only [aspis_core.r0.domain.fibre_point, aspis_core.field.CM31.new,
      aspis_core.r0.domain.rev18, lift, bind_ok, hrev_u]
    change (do
      let value ← aspis_core.field.CM31.pow { a := 2#u32, b := 1268011823#u32 } exp
      let t ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 value.a
      let t1 ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 value.b
      ok ({ x := t, y := t1 } : aspis_core.r0.domain.Point aspis_core.field.QM31)) =
        ok { x := px, y := py }
    simp only [hval, bind_ok, hpx, hpy]
  have hspec := (fibrePointOf_spec hRev queries q).1
  have hpt_eq : fibrePointOf hRev queries q = { x := px, y := py } :=
    Result.ok.injEq.mp (hspec.symm.trans hfp)
  have hval_cp : absCM31 val = Native.circlePower u32.val := by
    rw [hval_eq, hexp_val]
    rfl
  have hre : absM31 val.a = (Native.circlePower u32.val).re :=
    congrArg (fun z : FieldInstance54.CM31 => z.re) hval_cp
  have him : absM31 val.b = (Native.circlePower u32.val).im :=
    congrArg (fun z : FieldInstance54.CM31 => z.im) hval_cp
  rw [hpt_eq]
  constructor
  · rw [hpx_eq, hre]; rfl
  · rw [hpy_eq, him]; rfl

#print axioms fibrePointOf_eq_queryPoint

end PTOP.QuickPin3
end
