import R2LBridge4Padding
import ClientQM31SquareRefine

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [local instance] Classical.propDecidable

/-! ### `WideExact` field refinement over `FieldInstance54.WideE` -/

/-- Canonicality of a `WideExact` element (both `QM31` components canonical). -/
def CanonWideExact (x : aspis_core.field.wide_exact.WideExact) : Prop :=
  CanonQM31 x.c0 ∧ CanonQM31 x.c1

/-- Abstraction of a `WideExact` element to `FieldInstance54.WideE`. -/
def absWide (x : aspis_core.field.wide_exact.WideExact) : FieldInstance54.WideE :=
  ⟨absQ x.c0, absQ x.c1⟩

theorem wide_zero_canon : CanonWideExact aspis_core.field.wide_exact.WideExact.ZERO := by
  unfold CanonWideExact aspis_core.field.wide_exact.WideExact.ZERO
  exact ⟨qm31_zero_canon, qm31_zero_canon⟩

theorem wide_one_canon : CanonWideExact aspis_core.field.wide_exact.WideExact.ONE := by
  unfold CanonWideExact aspis_core.field.wide_exact.WideExact.ONE
  exact ⟨qm31_one_canon, qm31_zero_canon⟩

theorem absWide_zero : absWide aspis_core.field.wide_exact.WideExact.ZERO = 0 := by
  unfold absWide aspis_core.field.wide_exact.WideExact.ZERO
  apply QuadraticAlgebra.ext
  · exact absQM31_zero
  · exact absQM31_zero

theorem absWide_one : absWide aspis_core.field.wide_exact.WideExact.ONE = 1 := by
  unfold absWide aspis_core.field.wide_exact.WideExact.ONE
  apply QuadraticAlgebra.ext
  · exact absQM31_one
  · exact absQM31_zero

theorem absWide_eq_zero_iff (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) :
    absWide x = 0 ↔ x = aspis_core.field.wide_exact.WideExact.ZERO := by
  constructor
  · intro h
    have h0 : absQ x.c0 = 0 := by
      have := congrArg QuadraticAlgebra.re h; simpa [absWide] using this
    have h1 : absQ x.c1 = 0 := by
      have := congrArg QuadraticAlgebra.im h; simpa [absWide] using this
    have e0 := (absQM31_eq_zero_iff x.c0 hx.1).mp h0
    have e1 := (absQM31_eq_zero_iff x.c1 hx.2).mp h1
    rcases x with ⟨c0, c1⟩
    simp only at e0 e1
    subst e0; subst e1
    unfold aspis_core.field.wide_exact.WideExact.ZERO
    rfl
  · intro h; rw [h]; exact absWide_zero

theorem wide_eq_refines (x y : aspis_core.field.wide_exact.WideExact) :
    aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq x y =
      ok (decide (x = y)) := by
  rcases x with ⟨a0, a1⟩
  rcases y with ⟨b0, b1⟩
  simp only [aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact.eq,
    qm31_eq_refines, bind_ok]
  by_cases h0 : a0 = b0 <;> by_cases h1 : a1 = b1 <;> simp [h0, h1]

theorem wide_ne_zero_refines (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) :
    core.cmp.PartialEq.ne.trait_default
      aspis_core.field.wide_exact.WideExact.Insts.CoreCmpPartialEqWideExact
      x aspis_core.field.wide_exact.WideExact.ZERO =
      ok (decide (absWide x ≠ 0)) := by
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    wide_eq_refines, bind_ok]
  by_cases h : absWide x = 0
  · have hx0 := (absWide_eq_zero_iff x hx).mp h
    simp [h, hx0, absWide_zero]
  · have hxn : x ≠ aspis_core.field.wide_exact.WideExact.ZERO :=
      fun hx0 => h ((absWide_eq_zero_iff x hx).mpr hx0)
    simp [h, hxn]

theorem wide_add_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonWideExact x) (hy : CanonWideExact y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.add x y = ok z ∧
      CanonWideExact z ∧ absWide z = absWide x + absWide y := by
  obtain ⟨q0, hq0, cq0, eq0⟩ := qm31_add_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_add_refines x.c1 y.c1 hx.2 hy.2
  refine ⟨{ c0 := q0, c1 := q1 }, ?_, ⟨cq0, cq1⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.WideExact.add, hq0, hq1]
  · apply QuadraticAlgebra.ext
    · exact eq0
    · exact eq1

theorem wide_sub_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonWideExact x) (hy : CanonWideExact y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.sub x y = ok z ∧
      CanonWideExact z ∧ absWide z = absWide x - absWide y := by
  obtain ⟨q0, hq0, cq0, eq0⟩ := qm31_sub_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_sub_refines x.c1 y.c1 hx.2 hy.2
  refine ⟨{ c0 := q0, c1 := q1 }, ?_, ⟨cq0, cq1⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.WideExact.sub, hq0, hq1]
  · apply QuadraticAlgebra.ext
    · exact eq0
    · exact eq1

theorem wide_mul_u_refines (x : aspis_core.field.QM31) (hx : CanonQM31 x) :
    ∃ z, aspis_core.field.wide_exact.mul_u x = ok z ∧
      CanonQM31 z ∧ absQ z = FieldInstance54.wideU * absQ x := by
  obtain ⟨c, hc, cc, ec⟩ := cm31_mul_by_r_refines x.c1 hx.2
  refine ⟨{ c0 := c, c1 := x.c0 }, ?_, ⟨cc, hx.1⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.mul_u, hc]
  · apply QuadraticAlgebra.ext
    · change absCM31 c =
        FieldInstance54.wideU.re * (absQ x).re + FieldInstance54.qm31R * FieldInstance54.wideU.im * (absQ x).im
      simp only [FieldInstance54.wideU, absQ, absQM31, zero_mul, mul_one, zero_add]
      exact ec.trans (mul_comm _ _)
    · change absCM31 x.c0 =
        FieldInstance54.wideU.re * (absQ x).im + FieldInstance54.wideU.im * (absQ x).re +
        0 * FieldInstance54.wideU.im * (absQ x).im
      simp [FieldInstance54.wideU, absQ, absQM31]

theorem wide_mul_refines (x y : aspis_core.field.wide_exact.WideExact)
    (hx : CanonWideExact x) (hy : CanonWideExact y) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul x y = ok z ∧
      CanonWideExact z ∧ absWide z = absWide x * absWide y := by
  obtain ⟨ac, hac, cac, eac⟩ := qm31_mul_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨bd, hbd, cbd, ebd⟩ := qm31_mul_refines x.c1 y.c1 hx.2 hy.2
  obtain ⟨q, hq, cq, eq⟩ := qm31_add_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_add_refines y.c0 y.c1 hy.1 hy.2
  obtain ⟨cross, hcross, ccross, ecross⟩ := qm31_mul_refines q q1 cq cq1
  obtain ⟨q2, hq2, cq2, eq2⟩ := wide_mul_u_refines bd cbd
  obtain ⟨q3, hq3, cq3, eq3⟩ := qm31_add_refines ac q2 cac cq2
  obtain ⟨q4, hq4, cq4, eq4⟩ := qm31_sub_refines cross ac ccross cac
  obtain ⟨q5, hq5, cq5, eq5⟩ := qm31_sub_refines q4 bd cq4 cbd
  refine ⟨{ c0 := q3, c1 := q5 }, ?_, ⟨cq3, cq5⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.WideExact.mul, hac, hbd, hq, hq1, hcross, hq2, hq3, hq4, hq5]
  · apply QuadraticAlgebra.ext
    · change absQ q3 = absQ x.c0 * absQ y.c0 + FieldInstance54.wideU * absQ x.c1 * absQ y.c1
      rw [show absQ q3 = absQ ac + absQ q2 from eq3,
          show absQ ac = absQ x.c0 * absQ y.c0 from eac,
          eq2,
          show absQ bd = absQ x.c1 * absQ y.c1 from ebd]
      ring
    · change absQ q5 = absQ x.c0 * absQ y.c1 + absQ x.c1 * absQ y.c0 + 0 * absQ x.c1 * absQ y.c1
      rw [show absQ q5 = absQ q4 - absQ bd from eq5,
          show absQ q4 = absQ cross - absQ ac from eq4,
          show absQ cross = absQ q * absQ q1 from ecross,
          show absQ q = absQ x.c0 + absQ x.c1 from eq,
          show absQ q1 = absQ y.c0 + absQ y.c1 from eq1,
          show absQ ac = absQ x.c0 * absQ y.c0 from eac,
          show absQ bd = absQ x.c1 * absQ y.c1 from ebd]
      ring

theorem wide_square_refines (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.square x = ok z ∧
      CanonWideExact z ∧ absWide z = absWide x * absWide x := by
  obtain ⟨cross, hcross, ccross, ecross⟩ := qm31_mul_refines x.c0 x.c1 hx.1 hx.2
  obtain ⟨q, hq, cq, eq⟩ := qm31_square_refines x.c0 hx.1
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_square_refines x.c1 hx.2
  obtain ⟨q2, hq2, cq2, eq2⟩ := wide_mul_u_refines q1 cq1
  obtain ⟨q3, hq3, cq3, eq3⟩ := qm31_add_refines q q2 cq cq2
  obtain ⟨q4, hq4, cq4, eq4⟩ := qm31_add_refines cross cross ccross ccross
  refine ⟨{ c0 := q3, c1 := q4 }, ?_, ⟨cq3, cq4⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.WideExact.square, hcross, hq, hq1, hq2, hq3, hq4]
  · apply QuadraticAlgebra.ext
    · change absQ q3 = absQ x.c0 * absQ x.c0 + FieldInstance54.wideU * absQ x.c1 * absQ x.c1
      rw [show absQ q3 = absQ q + absQ q2 from eq3,
          show absQ q = absQ x.c0 ^ 2 from eq,
          eq2,
          show absQ q1 = absQ x.c1 ^ 2 from eq1]
      ring
    · change absQ q4 = absQ x.c0 * absQ x.c1 + absQ x.c1 * absQ x.c0 + 0 * absQ x.c1 * absQ x.c1
      rw [show absQ q4 = absQ cross + absQ cross from eq4,
          show absQ cross = absQ x.c0 * absQ x.c1 from ecross]
      ring

theorem wide_pow_loop_refines (n : Nat) :
    ∀ (e : U64) (acc base : aspis_core.field.wide_exact.WideExact),
      e.val < n → CanonWideExact acc → CanonWideExact base →
      ∃ z, aspis_core.field.wide_exact.WideExact.pow_loop e acc base = ok z ∧
        CanonWideExact z ∧ absWide z = absWide acc * (absWide base) ^ e.val := by
  induction n with
  | zero => intro e _ _ he; omega
  | succ n ih =>
    intro e acc base he hacc hbase
    unfold aspis_core.field.wide_exact.WideExact.pow_loop
    rw [loop.eq_1]
    dsimp only [aspis_core.field.wide_exact.WideExact.pow_loop.body]
    by_cases he0 : e = 0#u64
    · subst he0
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bind_ok]
      refine ⟨acc, rfl, hacc, ?_⟩
      change absWide acc = absWide acc * (absWide base) ^ 0
      simp
    · have he_ne : (e != 0#u64) = true := by simp [he0]
      have he_pos : 0 < e.val := by
        by_contra h
        apply he0
        apply UScalar.eq_of_val_eq
        change e.val = 0
        omega
      simp only [he_ne, ite_true, lift, bind_ok]
      have hshr_val : (U64.wrapping_shr e 1#u32).val = e.val / 2 := by
        change (e.bv >>> (1 % 64)).toNat = e.bv.toNat / 2
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hshr_lt : (U64.wrapping_shr e 1#u32).val < n := by omega
      obtain ⟨base1, hbase1, cbase1, ebase1⟩ := wide_square_refines base hbase
      have hand_val : (e &&& 1#u64).val = e.val % 2 := by
        simp only [HAnd.hAnd, AndOp.and, UScalar.and, UScalar.val, BitVec.toNat_and]
        exact Nat.and_one_is_mod e.bv.toNat
      by_cases hodd : e.val % 2 = 1
      · have hbit : ((e &&& 1#u64) != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro h
          have : (e &&& 1#u64).val = 0 := by rw [h]; rfl
          omega
        obtain ⟨acc1, hacc1, cacc1, eacc1⟩ := wide_mul_refines acc base hacc hbase
        simp only [hbit, ite_true, hacc1, hbase1, Std.bind_assoc, bind_ok]
        obtain ⟨z, hz, cz, ez⟩ := ih (U64.wrapping_shr e 1#u32) acc1 base1 hshr_lt cacc1 cbase1
        refine ⟨z, ?_, cz, ?_⟩
        · simpa only [aspis_core.field.wide_exact.WideExact.pow_loop,
            aspis_core.field.wide_exact.WideExact.pow_loop.body, lift, bind_ok] using hz
        · rw [ez, eacc1, ebase1, hshr_val]
          have hpow : e.val = 2 * (e.val / 2) + 1 := by omega
          calc absWide acc * absWide base * (absWide base * absWide base) ^ (e.val / 2)
              = absWide acc * (absWide base * ((absWide base) ^ 2) ^ (e.val / 2)) := by
                rw [sq]; ring
            _ = absWide acc * (absWide base) ^ (2 * (e.val / 2) + 1) := by
                rw [← pow_mul, pow_succ']
            _ = absWide acc * (absWide base) ^ e.val := by rw [← hpow]
      · have heven : e.val % 2 = 0 := by omega
        have hbit : ((e &&& 1#u64) != 0#u64) = false := by
          simp only [bne_eq_false_iff_eq]
          apply UScalar.eq_of_val_eq
          change (e &&& 1#u64).val = 0
          omega
        simp only [hbit, Bool.false_eq_true, ite_false, hbase1, Std.bind_assoc, bind_ok]
        obtain ⟨z, hz, cz, ez⟩ := ih (U64.wrapping_shr e 1#u32) acc base1 hshr_lt hacc cbase1
        refine ⟨z, ?_, cz, ?_⟩
        · simpa only [aspis_core.field.wide_exact.WideExact.pow_loop,
            aspis_core.field.wide_exact.WideExact.pow_loop.body, lift, bind_ok] using hz
        · rw [ez, ebase1, hshr_val]
          have hpow : e.val = 2 * (e.val / 2) := by omega
          calc absWide acc * (absWide base * absWide base) ^ (e.val / 2)
              = absWide acc * ((absWide base) ^ 2) ^ (e.val / 2) := by rw [sq]
            _ = absWide acc * (absWide base) ^ (2 * (e.val / 2)) := by rw [← pow_mul]
            _ = absWide acc * (absWide base) ^ e.val := by rw [← hpow]

theorem wide_pow_refines (x : aspis_core.field.wide_exact.WideExact) (e : U64)
    (hx : CanonWideExact x) :
    ∃ z, aspis_core.field.wide_exact.WideExact.pow x e = ok z ∧
      CanonWideExact z ∧ absWide z = (absWide x) ^ e.val := by
  obtain ⟨z, hz, cz, ez⟩ := wide_pow_loop_refines (e.val + 1) e
    aspis_core.field.wide_exact.WideExact.ONE x (Nat.lt_succ_self _) wide_one_canon hx
  refine ⟨z, ?_, cz, ?_⟩
  · exact hz
  · rw [ez, absWide_one, one_mul]

theorem wide_mul_m31_refines (x : aspis_core.field.wide_exact.WideExact)
    (m : aspis_core.field.M31) (hx : CanonWideExact x) (hm : CanonM31 m) :
    ∃ z, aspis_core.field.wide_exact.WideExact.mul_m31 x m = ok z ∧
      CanonWideExact z ∧
      absWide z = algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 m) * absWide x := by
  have hm_lt : m.val < aspis_core.field.P.val := by rw [emitted_P_val]; exact hm
  have hrem : (m % aspis_core.field.P) = ok m := by
    change UScalar.rem m aspis_core.field.P = ok m
    unfold UScalar.rem
    have hne : (aspis_core.field.P.val != 0) = true := by simp
    simp only [hne, ite_true]
    congr 1
    apply UScalar.eq_of_val_eq
    change m.val % aspis_core.field.P.val = m.val
    exact Nat.mod_eq_of_lt hm_lt
  obtain ⟨q0, hq0, cq0, eq0⟩ := qm31_mul_m31_refines x.c0 m hx.1 hm
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_mul_m31_refines x.c1 m hx.2 hm
  refine ⟨{ c0 := q0, c1 := q1 }, ?_, ⟨cq0, cq1⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.WideExact.mul_m31, hrem, hq0, hq1]
  · have halg : algebraMap FieldInstance54.M31 FieldInstance54.WideE (absM31 m) =
        ⟨algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m), 0⟩ := by
      rw [IsScalarTower.algebraMap_apply FieldInstance54.M31 FieldInstance54.QM31 FieldInstance54.WideE]
      rfl
    have halgQ : algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) =
        ⟨⟨absM31 m, 0⟩, ⟨0, 0⟩⟩ := by
      rw [IsScalarTower.algebraMap_apply FieldInstance54.M31 FieldInstance54.CM31 FieldInstance54.QM31]
      rfl
    rw [halg]
    apply QuadraticAlgebra.ext
    · change absQ q0 = algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) * absQ x.c0 +
        FieldInstance54.wideU * 0 * absQ x.c1
      rw [mul_zero, zero_mul, add_zero, halgQ]
      apply QuadraticAlgebra.ext
      · apply QuadraticAlgebra.ext
        · have := congrArg (fun z : FieldInstance54.QM31 => z.re.re) eq0
          simpa [absQ, absQM31, absCM31, mul_comm] using this
        · have := congrArg (fun z : FieldInstance54.QM31 => z.re.im) eq0
          simpa [absQ, absQM31, absCM31, mul_comm] using this
      · apply QuadraticAlgebra.ext
        · have := congrArg (fun z : FieldInstance54.QM31 => z.im.re) eq0
          simpa [absQ, absQM31, absCM31, mul_comm] using this
        · have := congrArg (fun z : FieldInstance54.QM31 => z.im.im) eq0
          simpa [absQ, absQM31, absCM31, mul_comm] using this
    · change absQ q1 = algebraMap FieldInstance54.M31 FieldInstance54.QM31 (absM31 m) * absQ x.c1 +
        0 * absQ x.c0 + 0 * 0 * absQ x.c1
      rw [zero_mul, add_zero, mul_zero, zero_mul, add_zero, halgQ]
      apply QuadraticAlgebra.ext
      · apply QuadraticAlgebra.ext
        · have := congrArg (fun z : FieldInstance54.QM31 => z.re.re) eq1
          simpa [absQ, absQM31, absCM31, mul_comm] using this
        · have := congrArg (fun z : FieldInstance54.QM31 => z.re.im) eq1
          simpa [absQ, absQM31, absCM31, mul_comm] using this
      · apply QuadraticAlgebra.ext
        · have := congrArg (fun z : FieldInstance54.QM31 => z.im.re) eq1
          simpa [absQ, absQM31, absCM31, mul_comm] using this
        · have := congrArg (fun z : FieldInstance54.QM31 => z.im.im) eq1
          simpa [absQ, absQM31, absCM31, mul_comm] using this

/-- Contract for `Option::Try::branch` on `some x` (opaque Rust stdlib extern). -/
def OptionTryBranchSome : Prop :=
  ∀ {α : Type} (x : α),
    core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) =
      ok (core.ops.control_flow.ControlFlow.Continue x)

theorem wide_try_inv_refines (hopt : OptionTryBranchSome)
    (x : aspis_core.field.wide_exact.WideExact) (hx : CanonWideExact x) (hn : absWide x ≠ 0) :
    ∃ z, aspis_core.field.wide_exact.WideExact.try_inv x = ok (some z) ∧
      CanonWideExact z ∧ absWide z = (absWide x)⁻¹ := by
  obtain ⟨q, hq, cq, eq⟩ := qm31_square_refines x.c0 hx.1
  obtain ⟨q1, hq1, cq1, eq1⟩ := qm31_square_refines x.c1 hx.2
  obtain ⟨q2, hq2, cq2, eq2⟩ := wide_mul_u_refines q1 cq1
  obtain ⟨norm, hnorm, cnorm, enorm⟩ := qm31_sub_refines q q2 cq cq2
  have enorm_model : absQ norm = QuadraticAlgebra.norm (absWide x) := by
    rw [show absQ norm = absQ q - absQ q2 from enorm,
        show absQ q = absQ x.c0 ^ 2 from eq,
        eq2,
        show absQ q1 = absQ x.c1 ^ 2 from eq1]
    simp [QuadraticAlgebra.norm_def, absWide, pow_two]
    ring
  have hnon : absQ norm ≠ 0 := by
    rw [enorm_model]
    exact mt QuadraticAlgebra.norm_eq_zero_iff_eq_zero.mp hn
  obtain ⟨ni, hni, cni, eni⟩ := qm31_try_inv_refines norm cnorm hnon
  obtain ⟨q3, hq3, cq3, eq3⟩ := qm31_mul_refines x.c0 ni hx.1 cni
  obtain ⟨q4, hq4, cq4, eq4⟩ := qm31_neg_refines x.c1 hx.2
  obtain ⟨q5, hq5, cq5, eq5⟩ := qm31_mul_refines q4 ni cq4 cni
  refine ⟨{ c0 := q3, c1 := q5 }, ?_, ⟨cq3, cq5⟩, ?_⟩
  · simp [aspis_core.field.wide_exact.WideExact.try_inv, hq, hq1, hq2, hnorm, hni, hopt ni,
      hq3, hq4, hq5]
  · have hmul_one : absWide { c0 := q3, c1 := q5 } * absWide x = 1 := by
      have hne_norm : QuadraticAlgebra.norm (absWide x) ≠ 0 := by
        rw [← enorm_model]; exact hnon
      apply QuadraticAlgebra.ext
      · change absQ q3 * absQ x.c0 + FieldInstance54.wideU * absQ q5 * absQ x.c1 = 1
        rw [show absQ q3 = absQ x.c0 * absQ ni from eq3,
            show absQ q5 = absQ q4 * absQ ni from eq5,
            show absQ q4 = -absQ x.c1 from eq4,
            show absQ ni = (absQ norm)⁻¹ from eni, enorm_model]
        have hnorm_eq : QuadraticAlgebra.norm (absWide x) =
            absQ x.c0 * absQ x.c0 - FieldInstance54.wideU * absQ x.c1 * absQ x.c1 := by
          simp [QuadraticAlgebra.norm_def, absWide]
        calc absQ x.c0 * (QuadraticAlgebra.norm (absWide x))⁻¹ * absQ x.c0 +
              FieldInstance54.wideU * (-absQ x.c1 * (QuadraticAlgebra.norm (absWide x))⁻¹) * absQ x.c1
            = (absQ x.c0 * absQ x.c0 - FieldInstance54.wideU * absQ x.c1 * absQ x.c1) *
              (QuadraticAlgebra.norm (absWide x))⁻¹ := by ring
          _ = QuadraticAlgebra.norm (absWide x) * (QuadraticAlgebra.norm (absWide x))⁻¹ := by
              rw [hnorm_eq]
          _ = 1 := mul_inv_cancel₀ hne_norm
      · change absQ q3 * absQ x.c1 + absQ q5 * absQ x.c0 + 0 * absQ q5 * absQ x.c1 = 0
        rw [show absQ q3 = absQ x.c0 * absQ ni from eq3,
            show absQ q5 = absQ q4 * absQ ni from eq5,
            show absQ q4 = -absQ x.c1 from eq4]
        ring
    exact eq_inv_of_mul_eq_one_left hmul_one

#print axioms wide_pow_refines
#print axioms wide_mul_m31_refines
#print axioms wide_try_inv_refines

end PTOP.R2L.C
end
