import R2LAttemptCWeightPower
import R2LAttemptCEarlyRecord
import ClientEmbeddings
import PlatformWord
import ProtocolRecords

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31 PVSim.SourceGuard
open AspisV8R15.ExactTowerBase
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

/-- Named hypothesis asserting totality of the opaque Aeneas library axiom
`core.num.U32.reverse_bits`. In Rust, `u32::reverse_bits` is a total
infallible bit-reversal instruction; in Lean, `FunsExternal.lean:126`
declares it as an opaque axiom `Std.U32 → Result Std.U32` with no totality
or value rule. -/
def ReverseBitsTotal : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = ok y

/-- Binary-power loop for `CM31` returns canonically for every canonical base and accumulator. -/
theorem cm31_pow_loop_total (exp : U64) (base acc : aspis_core.field.CM31)
    (cb : CanonCM31 base) (ca : CanonCM31 acc) :
    ∃ out, aspis_core.field.CM31.pow_loop exp base acc = ok out ∧ CanonCM31 out := by
  generalize hn : exp.val = n
  induction n using Nat.strong_induction_on generalizing exp base acc with
  | h n ih =>
    by_cases positive : 0 < exp.val
    · have hgt : exp > 0#u64 := by scalar_tac
      obtain ⟨next, he, cn⟩ : ∃ next,
          (if (exp &&& 1#u64) = 1#u64 then aspis_core.field.CM31.mul acc base else ok acc) = ok next ∧
          CanonCM31 next := by
        by_cases odd : exp.val % 2 = 1
        · obtain ⟨out, ho, co, _⟩ := cm31_mul_refines acc base ca cb
          exact ⟨out, by rw [if_pos ((weight_power_low_bit exp).mpr odd), ho], co⟩
        · exact ⟨acc, by rw [if_neg (fun h => odd ((weight_power_low_bit exp).mp h))], ca⟩
      obtain ⟨square, hs, cs, _⟩ := cm31_square_refines base cb
      let half := U64.wrapping_shr exp 1#u32
      have hv : half.val = exp.val / 2 := weight_power_shift exp
      have less : half.val < n := by rw [hv]; omega
      obtain ⟨out, ho, co⟩ := ih half.val less half square next cs cn rfl
      refine ⟨out, ?_, co⟩
      unfold aspis_core.field.CM31.pow_loop at ho ⊢
      rw [loop]
      simpa only [aspis_core.field.CM31.pow_loop.body, hgt, ite_true, lift, bind_ok, he, hs, half] using ho
    · have hnot : ¬ exp > 0#u64 := by scalar_tac
      refine ⟨acc, ?_, ca⟩
      unfold aspis_core.field.CM31.pow_loop
      rw [loop]
      simp only [aspis_core.field.CM31.pow_loop.body, hnot, ite_false, bind_ok]

theorem cm31_pow_total (base : aspis_core.field.CM31) (exp : U64) (cb : CanonCM31 base) :
    ∃ out, aspis_core.field.CM31.pow base exp = ok out ∧ CanonCM31 out :=
  cm31_pow_loop_total exp base aspis_core.field.CM31.ONE cb cm31_one_canon

/-- `QM31.CodeField.from_m31` returns a canonical `QM31` for any `M31`. -/
theorem qm31_codefield_from_m31_total (v : aspis_core.field.M31) :
    ∃ out, aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 v = ok out ∧
      CanonQM31 out := by
  have hPval : aspis_core.field.P.val = 2147483647 := by
    unfold aspis_core.field.P; rfl
  have hPpos : 0 < aspis_core.field.P.val := by rw [hPval]; omega
  obtain ⟨m, hm, hmval⟩ : ∃ m : aspis_core.field.M31,
      (v % aspis_core.field.P) = ok m ∧ m.val = v.val % 2147483647 := by
    refine ⟨UScalar.ofNatCore (v.val % aspis_core.field.P.val) (by
      have := Nat.mod_lt v.val hPpos
      change v.val % aspis_core.field.P.val < 2 ^ 32
      omega), ?_, ?_⟩
    · have hne : (aspis_core.field.P.val != 0) = true := by rw [hPval]; decide
      simp only [HMod.hMod, UScalar.rem, hne, ite_true, Result.ok.injEq]
      apply UScalar.eq_of_val_eq
      change (v.bv.umod aspis_core.field.P.bv).toNat = v.val % aspis_core.field.P.val
      exact BitVec.toNat_umod
    · simp [hPval]
  have hcm : CanonM31 m := by
    change m.val < 2147483647
    rw [hmval]
    exact Nat.mod_lt v.val (by omega)
  have hccm : CanonCM31 { a := m, b := aspis_core.field.M31.ZERO } :=
    ⟨hcm, m31_zero_canon⟩
  obtain ⟨q, hq, cq, _⟩ := qm31_from_cm31_refines { a := m, b := aspis_core.field.M31.ZERO } hccm
  refine ⟨q, ?_, cq⟩
  simp only [aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
    aspis_core.field.CM31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
    aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31,
    aspis_core.field.CM31.from_m31, hm, bind_ok, hq]

/-- Under `ReverseBitsTotal`, `fibre_point` at `QM31` returns a canonical point for every `u`. -/
theorem fibre_point_total (hRev : ReverseBitsTotal) (u : Usize) :
    ∃ p, aspis_core.r0.domain.fibre_point aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField u = ok p ∧
      CanonQM31 p.x ∧ CanonQM31 p.y := by
  obtain ⟨rev, hrev⟩ := hRev (UScalar.cast .U32 u)
  have hg : CanonCM31 { a := 2#u32, b := 1268011823#u32 } := by
    constructor <;> (change _ < 2147483647; decide)
  let exp : U64 := U64.wrapping_add 1024#u64
    (U64.wrapping_mul 4096#u64 (UScalar.cast .U64 (Usize.wrapping_shr (UScalar.cast .Usize rev) 14#u32)))
  obtain ⟨val, hval, _⟩ := cm31_pow_total { a := 2#u32, b := 1268011823#u32 } exp hg
  obtain ⟨px, hpx, cpx⟩ := qm31_codefield_from_m31_total val.a
  obtain ⟨py, hpy, cpy⟩ := qm31_codefield_from_m31_total val.b
  refine ⟨{ x := px, y := py }, ?_, cpx, cpy⟩
  simp only [aspis_core.r0.domain.fibre_point, aspis_core.field.CM31.new,
    aspis_core.r0.domain.rev18, lift, bind_ok, hrev]
  change (do
    let value ← aspis_core.field.CM31.pow { a := 2#u32, b := 1268011823#u32 } exp
    let t ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 value.a
    let t1 ← aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.from_m31 value.b
    ok ({ x := t, y := t1 } : aspis_core.r0.domain.Point aspis_core.field.QM31)) =
      ok { x := px, y := py }
  simp only [hval, bind_ok, hpx, hpy]

/-- On 64-bit platforms, `WORD_LEN = 2^20 = 1048576`. -/
theorem word_len_val (_platform : PlatformWord64) :
    ∃ w : Usize, aspis_core.r0.WORD_LEN = ok w ∧ w.val = 1048576 := by
  unfold aspis_core.r0.WORD_LEN
  obtain ⟨w, hw, hwv⟩ := PlatformWord.usize_one_shiftLeft_iscalar_ok 20#i32 (by decide) (by decide)
  exact ⟨w, hw, hwv⟩

/-- Pure algebra: evaluating `circleEval` at the four signed fibre points `(±x, ±y)`
equals the four slots of `circleFibre q x y`. -/
theorem circleEval_fibre_slots {F : Type*} [Field F] {n : Nat}
    (q : PTOP.ProtocolRecords.Vec F (4 * n)) (x y : F) (s : Fin 4) :
    let xs := if s.val = 0 ∨ s.val = 1 then x else -x
    let ys := if s.val = 0 ∨ s.val = 3 then y else -y
    PTOP.ProtocolRecords.circleEval q xs ys = PTOP.ProtocolRecords.circleFibre q x y s := by
  have hchan_neg : PTOP.ProtocolRecords.circleChannels q (-x) =
      PTOP.ProtocolRecords.circleChannels q x := by
    funext t
    unfold PTOP.ProtocolRecords.circleChannels
    have hsq : 2 * (-x) * (-x) - 1 = 2 * x * x - 1 := by ring
    rw [hsq]
  fin_cases s <;>
    simp [PTOP.ProtocolRecords.circleEval, PTOP.ProtocolRecords.circleFibre,
      PTOP.ProtocolRecords.phiInverse, hchan_neg] <;>
    ring

/-- For an in-range query `query < 262144` and slot `s < 4`, `InitialIndex.new`
succeeds and `stored_point` returns a canonical point whose `circleEval` equals
`circleFibre` at the canonical `fibre_point` of `query`. -/
theorem stored_point_fibre_spec (platform : PlatformWord64) (hRev : ReverseBitsTotal)
    (query : U32) (hq : query.val < 262144) (s : Usize) (hs : s.val < 4) :
    let i2 := Usize.wrapping_add (Usize.wrapping_mul 4#usize (UScalar.cast .Usize query)) s
    aspis_core.r0.domain.InitialIndex.new i2 = ok (.Ok i2) ∧
    ∀ p, aspis_core.r0.domain.fibre_point
        aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField (UScalar.cast .Usize query) = ok p →
      CanonQM31 p.x → CanonQM31 p.y →
      ∃ ps, aspis_core.r0.domain.stored_point
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField i2 = ok ps ∧
        CanonQM31 ps.x ∧ CanonQM31 ps.y ∧
        ∀ (v : PTOP.ProtocolRecords.Vec FieldInstance54.QM31 (4 * 256)),
          PTOP.ProtocolRecords.circleEval v (iota (absQM31 ps.x)) (iota (absQM31 ps.y)) =
            PTOP.ProtocolRecords.circleFibre v (iota (absQM31 p.x)) (iota (absQM31 p.y)) ⟨s.val, hs⟩ := by
  intro i2
  have hcast_val : (UScalar.cast .Usize query).val = query.val :=
    PlatformWord.cast_u32_to_usize_val query
  have hmul_val : (Usize.wrapping_mul 4#usize (UScalar.cast .Usize query)).val = 4 * query.val := by
    have h4 : (4#usize).val = 4 := rfl
    rw [PlatformWord.usize_wrapping_mul_val 4#usize (UScalar.cast .Usize query) (by rw [h4, hcast_val]; omega), h4, hcast_val]
  have hi2_val : i2.val = 4 * query.val + s.val := by
    dsimp only [i2]
    rw [PlatformWord.usize_wrapping_add_val _ s (by rw [hmul_val]; omega), hmul_val]
  obtain ⟨wl, hwl, hwl_val⟩ := word_len_val platform
  have hi2_lt : i2 < wl := by
    change i2.val < wl.val
    rw [hi2_val, hwl_val]
    omega
  constructor
  · simp only [aspis_core.r0.domain.InitialIndex.new, hwl, bind_ok, hi2_lt, ite_true]
  · intro p hp cpx cpy
    have h4bv : ((4#usize).bv != 0) = true := by
      simp only [bne_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      change 4 = 0 at this
      omega
    have h4val : ((4#usize).val != 0) = true := by decide
    have hdiv : (i2 / 4#usize) = ok (UScalar.cast .Usize query) := by
      simp only [HDiv.hDiv, UScalar.div, h4bv, ite_true, Result.ok.injEq]
      apply UScalar.eq_of_val_eq
      change i2.val / 4 = (UScalar.cast .Usize query).val
      rw [hi2_val, hcast_val]
      omega
    have hrem : (i2 % 4#usize) = ok s := by
      simp only [HMod.hMod, UScalar.rem, h4val, ite_true, Result.ok.injEq]
      apply UScalar.eq_of_val_eq
      change i2.val % 4 = s.val
      rw [hi2_val]
      omega
    have hparent : aspis_core.r0.domain.parent_index i2 = ok (UScalar.cast .Usize query) := by
      simp only [aspis_core.r0.domain.parent_index, hdiv, bind_ok]
    have hslot : aspis_core.r0.domain.slot_index i2 = ok s := by
      simp only [aspis_core.r0.domain.slot_index, hrem, bind_ok]
    obtain ⟨nx, hnx, cnx, enx⟩ := qm31_neg_refines p.x cpx
    obtain ⟨ny, hny, cny, eny⟩ := qm31_neg_refines p.y cpy
    have hs_cases : s.val = 0 ∨ s.val = 1 ∨ s.val = 2 ∨ s.val = 3 := by omega
    rcases hs_cases with h0 | h1 | h2 | h3
    · refine ⟨p, ?_, cpx, cpy, ?_⟩
      · simp only [aspis_core.r0.domain.stored_point, hparent, hp, hslot, bind_ok, h0]
      · intro v
        have h := circleEval_fibre_slots v (iota (absQM31 p.x)) (iota (absQM31 p.y)) ⟨s.val, hs⟩
        simpa only [h0, ite_true, true_or] using h
    · refine ⟨{ x := p.x, y := ny }, ?_, cpx, cny, ?_⟩
      · simp only [aspis_core.r0.domain.stored_point, hparent, hp, hslot, bind_ok, h1,
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField,
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.neg, hny]
      · intro v
        have h := circleEval_fibre_slots v (iota (absQM31 p.x)) (iota (absQM31 p.y)) ⟨s.val, hs⟩
        simpa only [h1, eny, map_neg, ite_true, ite_false, or_true, false_or, one_ne_zero,
          show (1 : Nat) ≠ 3 by decide] using h
    · refine ⟨{ x := nx, y := ny }, ?_, cnx, cny, ?_⟩
      · simp only [aspis_core.r0.domain.stored_point, hparent, hp, hslot, bind_ok, h2,
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField,
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.neg, hnx, hny]
      · intro v
        have h := circleEval_fibre_slots v (iota (absQM31 p.x)) (iota (absQM31 p.y)) ⟨s.val, hs⟩
        simpa only [h2, enx, eny, map_neg, ite_false, show (2 : Nat) ≠ 0 by decide,
          show (2 : Nat) ≠ 1 by decide, show (2 : Nat) ≠ 3 by decide, or_self] using h
    · refine ⟨{ x := nx, y := p.y }, ?_, cnx, cpy, ?_⟩
      · simp only [aspis_core.r0.domain.stored_point, hparent, hp, hslot, bind_ok, h3,
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField,
          aspis_core.field.QM31.Insts.Aspis_coreR0ScalarCodeField.neg, hnx]
      · intro v
        have h := circleEval_fibre_slots v (iota (absQM31 p.x)) (iota (absQM31 p.y)) ⟨s.val, hs⟩
        simpa only [h3, enx, map_neg, ite_true, ite_false, or_true,
          show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, or_self] using h

#print axioms cm31_pow_loop_total
#print axioms cm31_pow_total
#print axioms qm31_codefield_from_m31_total
#print axioms fibre_point_total
#print axioms word_len_val
#print axioms circleEval_fibre_slots
#print axioms stored_point_fibre_spec
end PTOP.R2L.C
end
