import R2LGlueModelColsA
import SatNativeDomain
import PlatformWord

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
namespace PTOP.R2L.Glue

open Aeneas Aeneas.Std Result ProverAspis aspis_prover
open PTOP.R2L PTOP.Satisfier PTOP.Satisfier.Native

attribute [local instance] FieldInstance54.m31PrimeFact FieldInstance54.cm31Rootless FieldInstance54.qm31Rootless
attribute [local instance] Classical.propDecidable Classical.decEq

local instance : Inhabited (aspis_core.r0.domain.Point aspis_core.field.M31) :=
  ⟨{ x := aspis_core.field.M31.ZERO, y := aspis_core.field.M31.ZERO }⟩

theorem usize_add1_val (_platform : I1.PlatformWord64) (u : Usize) (hu : u.val < 2 ^ 18) :
    (Usize.wrapping_add u 1#usize).val = u.val + 1 :=
  PlatformWord.usize_wrapping_add_one u (by omega)

theorem usize_mul2_val (_platform : I1.PlatformWord64) (j : Usize) (hj : j.val < 2 ^ 18) :
    (Usize.wrapping_mul 2#usize j).val = 2 * j.val := by
  have h2 : (2#usize).val = 2 := rfl
  simpa [h2] using PlatformWord.usize_wrapping_mul_val 2#usize j (by rw [h2]; omega)

/-!
# `host_commitment.EncodingDomain.new` Value Alignment with `PTOP.Satisfier.Native`

Proves that when `host_commitment.EncodingDomain.new = ok (.Ok dom)` succeeds (under
`I1.PlatformWord64`, `I2.StdVecReserveContents`, and the Rust `u32::reverse_bits` contract
`StdU32ReverseBitsRow`), the resulting `dom` satisfies `DomainValuesOk dom`:
1. `dom.xy` has length `2^18` and `dom.xy[u] = Native.queryPoint u` for every `u < 2^18`.
2. `dom.levels` has length `9`, with `dom.levels[d].length = 2^(18 - d)`, canonical M31 entries.
3. `dom.levels[0][u] = 2 * (Native.queryPoint u).1^2 - 1` for every `u < 2^18`.
4. `dom.levels[d + 1][u / 2] = 2 * (dom.levels[d][u])^2 - 1` for every `d < 8`, `u < 2^(18 - d)`.
-/

/-- Rust stdlib contract for `core::num::{u32}::reverse_bits` (new library row; not adopted as axiom). -/
def StdU32ReverseBitsRow : Prop :=
  ∀ x : U32, ∃ y : U32, core.num.U32.reverse_bits x = ok y ∧
    ∀ b : Fin 32, y.val.testBit b.val = x.val.testBit (31 - b.val)

/-! ## 1. `rev18` Alignment -/

private theorem nat_eq_sum_testBit (k x : Nat) (hx : x < 2 ^ k) :
    (∑ i : Fin k, if x.testBit i.val then 2 ^ i.val else 0) = x := by
  induction k generalizing x with
  | zero => simp; omega
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.pow_zero, Fin.val_succ]
    have hshift : ∀ i : Fin m,
        (if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      intro i
      rw [Nat.testBit_succ, Nat.pow_succ]
      split_ifs <;> ring
    have hsum : (∑ i : Fin m, if x.testBit (i.val + 1) then 2 ^ (i.val + 1) else 0) =
        2 * (∑ i : Fin m, if (x / 2).testBit i.val then 2 ^ i.val else 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hshift i
    rw [hsum, ih (x / 2) (by rw [Nat.pow_succ] at hx; omega)]
    by_cases hmod : x % 2 = 1
    · have htb : x.testBit 0 = true := by simp [Nat.testBit_zero, hmod]
      rw [htb]; simp; omega
    · have htb : x.testBit 0 = false := by simp [Nat.testBit_zero, hmod]
      rw [htb]; simp; omega

theorem rev18_eq_native (_platform : I1.PlatformWord64) (hrev : StdU32ReverseBitsRow)
    (u : aspis_core.r0.domain.FibreIndex) (hu : u.val < 2 ^ 18) :
    ∃ y : Usize, aspis_core.r0.domain.rev18 u = ok y ∧
      y.val = Native.rev18 u.val ∧ y.val < 2 ^ 18 := by
  unfold aspis_core.r0.domain.rev18
  simp only [lift, bind_ok]
  have hcast1 : (UScalar.cast .U32 u).val = u.val := by
    have hlt : u.val < 2 ^ UScalarTy.U32.numBits := by
      change u.val < 2 ^ 32; omega
    exact UScalar.cast_val_mod_pow_of_inBounds_eq .U32 u hlt
  obtain ⟨y32, hy32_eq, hy32_bits⟩ := hrev (UScalar.cast .U32 u)
  rw [hy32_eq]; simp only [bind_ok]
  have hcast2 : (UScalar.cast .Usize y32).val = y32.val :=
    PlatformWord.cast_u32_to_usize_val y32
  have hshr : (Usize.wrapping_shr (UScalar.cast .Usize y32) 14#u32).val = y32.val / 2 ^ 14 := by
    have h := PlatformWord.usize_wrapping_shr_val (UScalar.cast .Usize y32) 14#u32 (by decide)
    have h14 : (14#u32).val = 14 := rfl
    rw [hcast2, h14] at h
    exact h
  have hlt18 : y32.val / 2 ^ 14 < 2 ^ 18 := by
    have := y32.hBounds; change y32.val < 2 ^ 32 at this; omega
  refine ⟨Usize.wrapping_shr (UScalar.cast .Usize y32) 14#u32, rfl, ?_, by rw [hshr]; exact hlt18⟩
  rw [hshr, ← nat_eq_sum_testBit 18 (y32.val / 2 ^ 14) hlt18]
  unfold Native.rev18
  refine Finset.sum_bij (fun i _ => (⟨17 - i.val, by omega⟩ : Fin 18)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    have h := congrArg Fin.val hab; dsimp at h; exact Fin.ext (by omega)
  · intro j _
    refine ⟨⟨17 - j.val, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro i _
    have htb : (y32.val / 2 ^ 14).testBit i.val = y32.val.testBit (i.val + 14) := by
      rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
      congr 1; omega
    have hbit := hy32_bits ⟨i.val + 14, by omega⟩
    dsimp at hbit
    have h31 : 31 - (i.val + 14) = 17 - i.val := by omega
    rw [htb, hbit, hcast1, h31]
    have h17 : 17 - (17 - i.val) = i.val := by omega
    simp only [h17]

/-! ## 2. Circle Generator Identities in `FieldInstance54.CM31` -/

def circleGen : FieldInstance54.CM31 := ⟨2, 1268011823⟩

private theorem circleGen_norm : circleGen.re * circleGen.re + circleGen.im * circleGen.im = 1 := by
  decide

private theorem circle_unit_mul {z w : FieldInstance54.CM31}
    (hz : z.re * z.re + z.im * z.im = 1) (hw : w.re * w.re + w.im * w.im = 1) :
    (z * w).re * (z * w).re + (z * w).im * (z * w).im = 1 := by
  have h : (z * w).re * (z * w).re + (z * w).im * (z * w).im =
      (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im) := by
    simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]; ring
  rw [h, hz, hw, one_mul]

private theorem circleGen_pow_unit (e : Nat) :
    (circleGen ^ e).re * (circleGen ^ e).re + (circleGen ^ e).im * (circleGen ^ e).im = 1 := by
  induction e with
  | zero => simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  | succ n ih =>
    rw [pow_succ]
    exact circle_unit_mul ih circleGen_norm

private theorem circle_unit_sq_re {z : FieldInstance54.CM31}
    (hz : z.re * z.re + z.im * z.im = 1) :
    (z * z).re = 2 * z.re * z.re - 1 := by
  have h1 : (z * z).re = z.re * z.re - z.im * z.im := by
    simp [QuadraticAlgebra.re_mul]; ring
  have h2 : z.im * z.im = 1 - z.re * z.re := eq_sub_of_add_eq' hz
  rw [h1, h2]; ring

theorem circleGen_pow_double_re (e : Nat) :
    (circleGen ^ (2 * e)).re = 2 * (circleGen ^ e).re * (circleGen ^ e).re - 1 := by
  have h2 : circleGen ^ (2 * e) = circleGen ^ e * circleGen ^ e := by
    rw [two_mul, pow_add]
  rw [h2]
  exact circle_unit_sq_re (circleGen_pow_unit e)

private def sqRepeat : Nat → FieldInstance54.CM31 → FieldInstance54.CM31
  | 0, z => z
  | n + 1, z => sqRepeat n (z * z)

private theorem sqRepeat_eq_pow (n : Nat) (z : FieldInstance54.CM31) :
    sqRepeat n z = z ^ (2 ^ n) := by
  induction n generalizing z with
  | zero => simp [sqRepeat]
  | succ m ih =>
    simp only [sqRepeat, ih]
    rw [← sq, ← pow_mul, Nat.mul_comm, ← Nat.pow_succ]

theorem circleGen_pow_2_30 : circleGen ^ (2 ^ 30) = -1 := by
  rw [← sqRepeat_eq_pow]
  decide

theorem rev18_add_pow2 (d j : Nat) (hd : d < 8) (hj : 2 * j + 1 < 2 ^ (18 - d)) :
    Native.rev18 (2 ^ d * (2 * j + 1)) = Native.rev18 (2 ^ d * (2 * j)) + 2 ^ (17 - d) := by
  unfold Native.rev18
  have hmem : (⟨d, by omega⟩ : Fin 18) ∈ Finset.univ := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hbit_odd : (2 ^ d * (2 * j + 1)).testBit d = true := by
    rw [Nat.mul_comm, Nat.testBit_mul_two_pow]
    simp [Nat.testBit_zero]
  have hbit_even : (2 ^ d * (2 * j)).testBit d = false := by
    rw [Nat.mul_comm, Nat.testBit_mul_two_pow]
    simp [Nat.testBit_zero]
  have hrest : ∀ i ∈ Finset.univ.erase (⟨d, by omega⟩ : Fin 18),
      (if (2 ^ d * (2 * j + 1)).testBit i.val then 2 ^ (17 - i.val) else 0) =
      (if (2 ^ d * (2 * j)).testBit i.val then 2 ^ (17 - i.val) else 0) := by
    intro i hi
    have hne : i.val ≠ d := fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)
    by_cases hlt : i.val < d
    · have h1 : (2 ^ d * (2 * j + 1)).testBit i.val = false := by
        rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [show ¬ d ≤ i.val by omega]
      have h2 : (2 ^ d * (2 * j)).testBit i.val = false := by
        rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [show ¬ d ≤ i.val by omega]
      rw [h1, h2]
    · have hge : d < i.val := by omega
      have h1 : (2 ^ d * (2 * j + 1)).testBit i.val = (2 * j + 1).testBit (i.val - d) := by
        rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [show d ≤ i.val by omega]
      have h2 : (2 ^ d * (2 * j)).testBit i.val = (2 * j).testBit (i.val - d) := by
        rw [Nat.mul_comm, Nat.testBit_mul_two_pow]; simp [show d ≤ i.val by omega]
      have hpos : ∃ k, i.val - d = k + 1 := ⟨i.val - d - 1, by omega⟩
      obtain ⟨k, hk⟩ := hpos
      rw [h1, h2, hk, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 * j + 1) / 2 = (2 * j) / 2 := by omega
      rw [hdiv]
  rw [Finset.sum_congr rfl hrest]
  simp only [hbit_odd, hbit_even, ↓reduceIte, Bool.false_eq_true, zero_add]
  omega

/-! ## 3. `CM31.pow` and `fibre_point` Refinement -/

theorem m31_double_refines_dn (a : aspis_core.field.M31) (ha : CanonM31 a) :
    ∃ r, aspis_core.field.M31.double a = ok r ∧ CanonM31 r ∧
      PVQM31.absM31 r = PVQM31.absM31 a + PVQM31.absM31 a := by
  unfold aspis_core.field.M31.double
  obtain ⟨r, hr, hval, hcan⟩ := PVQM31.m31_add_refines a a ha ha
  exact ⟨r, hr, hval, hcan⟩

private theorem cm31_pow_loop_refines :
    ∀ (k : Nat) (exp : U64) (base acc : aspis_core.field.CM31),
      exp.val < 2 ^ k → PVQM31.CanonCM31 base → PVQM31.CanonCM31 acc →
      ∃ out, aspis_core.field.CM31.pow_loop exp base acc = ok out ∧
        PVQM31.CanonCM31 out ∧
        PVQM31.absCM31 out = PVQM31.absCM31 acc * (PVQM31.absCM31 base) ^ exp.val := by
  intro k
  induction k with
  | zero =>
    intro exp base acc hexp _ hacc
    have he0 : exp = 0#u64 := by
      apply UScalar.eq_of_val_eq; change exp.val = 0; omega
    subst he0
    refine ⟨acc, ?_, hacc, by simp⟩
    unfold aspis_core.field.CM31.pow_loop
    rw [loop]
    unfold aspis_core.field.CM31.pow_loop.body
    simp [bind_ok]
  | succ m ih =>
    intro exp base acc hexp hbase hacc
    by_cases hgt : exp > 0#u64
    · obtain ⟨base1, hsq, hbase1_c, hbase1_v⟩ := PVQM31.cm31_square_refines base hbase
      have hshr_val : (U64.wrapping_shr exp 1#u32).val = exp.val / 2 := by
        have h1 : (1#u32).val % UScalarTy.U64.numBits = 1 := by decide
        change (exp.bv >>> ((1#u32).val % UScalarTy.U64.numBits)).toNat = _
        rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have hshr_lt : (U64.wrapping_shr exp 1#u32).val < 2 ^ m := by
        rw [hshr_val]; rw [Nat.pow_succ] at hexp; omega
      have hand_val : (exp &&& 1#u64).val = exp.val % 2 := by
        have h : (exp &&& 1#u64).val = exp.val &&& (1#u64).val :=
          BitVec.toNat_and exp.bv (1#u64).bv
        rw [h]
        exact Nat.and_one_is_mod exp.val
      by_cases hodd : (exp &&& 1#u64) = 1#u64
      · have hmod1 : exp.val % 2 = 1 := by rw [← hand_val, hodd]; rfl
        obtain ⟨acc1, hmul, hacc1_c, hacc1_v⟩ := PVQM31.cm31_mul_refines acc base hacc hbase
        obtain ⟨out, hloop, hout_c, hout_v⟩ := ih (U64.wrapping_shr exp 1#u32) base1 acc1
          hshr_lt hbase1_c hacc1_c
        refine ⟨out, ?_, hout_c, ?_⟩
        · unfold aspis_core.field.CM31.pow_loop
          rw [loop]
          have hbody : aspis_core.field.CM31.pow_loop.body exp base acc =
              ok (ControlFlow.cont (U64.wrapping_shr exp 1#u32, base1, acc1)) := by
            unfold aspis_core.field.CM31.pow_loop.body
            simp only [ite_eq_left hgt, lift, bind_ok, ite_eq_left hodd, hmul, hsq]
          simp only [hbody, bind_ok]; exact hloop
        · rw [hout_v, hacc1_v, hbase1_v, hshr_val]
          have hexp_eq : exp.val = 1 + 2 * (exp.val / 2) := by omega
          conv_rhs => rw [hexp_eq, pow_add, pow_one, pow_mul]
          rw [sq]; ring
      · have hmod0 : exp.val % 2 = 0 := by
          have hne : exp.val % 2 ≠ 1 := by
            intro h1; apply hodd; apply UScalar.eq_of_val_eq; rw [hand_val, h1]; rfl
          omega
        obtain ⟨out, hloop, hout_c, hout_v⟩ := ih (U64.wrapping_shr exp 1#u32) base1 acc
          hshr_lt hbase1_c hacc
        refine ⟨out, ?_, hout_c, ?_⟩
        · unfold aspis_core.field.CM31.pow_loop
          rw [loop]
          have hbody : aspis_core.field.CM31.pow_loop.body exp base acc =
              ok (ControlFlow.cont (U64.wrapping_shr exp 1#u32, base1, acc)) := by
            unfold aspis_core.field.CM31.pow_loop.body
            simp only [ite_eq_left hgt, lift, bind_ok, ite_eq_right hodd, hsq]
          simp only [hbody, bind_ok]; exact hloop
        · rw [hout_v, hbase1_v, hshr_val]
          have hexp_eq : exp.val = 2 * (exp.val / 2) := by omega
          rw [← pow_mul, ← hexp_eq]
    · have he0 : exp.val = 0 := by
        have hle : ¬ (0 < exp.val) := fun h => hgt (by simpa [UScalar.lt_equiv] using h)
        omega
      refine ⟨acc, ?_, hacc, by rw [he0]; simp⟩
      unfold aspis_core.field.CM31.pow_loop
      rw [loop]
      unfold aspis_core.field.CM31.pow_loop.body
      simp only [ite_eq_right hgt, bind_ok]

private theorem u64_lin_1024_4096 (x : U64) (hx : x.val < 2 ^ 18) :
    (U64.wrapping_add 1024#u64 (U64.wrapping_mul 4096#u64 x)).val = 1024 + 4096 * x.val := by
  have hmul : (U64.wrapping_mul 4096#u64 x).val = 4096 * x.val := by
    rw [U64.wrapping_mul_val_eq]
    have : 4096 * x.val < 2 ^ 64 := by omega
    simpa [UScalar.size_def] using Nat.mod_eq_of_lt this
  rw [U64.wrapping_add_val_eq, hmul]
  have : 1024 + 4096 * x.val < 2 ^ 64 := by omega
  simpa [UScalar.size_def] using Nat.mod_eq_of_lt this

theorem fibre_point_m31_eq_queryPoint (platform : I1.PlatformWord64)
    (hrev : StdU32ReverseBitsRow) (u : aspis_core.r0.domain.FibreIndex) (hu : u.val < 2 ^ 18) :
    ∃ p : aspis_core.r0.domain.Point aspis_core.field.M31,
      aspis_core.r0.domain.fibre_point aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField u = ok p ∧
      CanonM31 p.x ∧ CanonM31 p.y ∧
      (FieldInstanceVb.embed (PVQM31.absM31 p.x), FieldInstanceVb.embed (PVQM31.absM31 p.y)) =
        Native.queryPoint u.val := by
  unfold aspis_core.r0.domain.fibre_point
  have hg_new : aspis_core.field.CM31.new 2#u32 1268011823#u32 = ok { a := 2#u32, b := 1268011823#u32 } := rfl
  obtain ⟨r, hr_eq, hr_val, hr_lt⟩ := rev18_eq_native platform hrev u hu
  rw [hg_new, hr_eq]; simp only [lift, bind_ok]
  have hcast : (UScalar.cast .U64 r).val = r.val :=
    PlatformWord.cast_usize_to_u64_val r
  have hadd : (U64.wrapping_add 1024#u64 (U64.wrapping_mul 4096#u64 (UScalar.cast .U64 r))).val =
      1024 + 4096 * r.val := by
    rw [u64_lin_1024_4096 (UScalar.cast .U64 r) (by rw [hcast]; exact hr_lt), hcast]
  have hgc : PVQM31.CanonCM31 { a := 2#u32, b := 1268011823#u32 } :=
    ⟨show (2#u32).val < 2147483647 by decide, show (1268011823#u32).val < 2147483647 by decide⟩
  have h1c : PVQM31.CanonCM31 aspis_core.field.CM31.ONE :=
    ⟨show aspis_core.field.CM31.ONE.a.val < 2147483647 by unfold aspis_core.field.CM31.ONE; decide,
     show aspis_core.field.CM31.ONE.b.val < 2147483647 by unfold aspis_core.field.CM31.ONE; decide⟩
  have hpow_def : ∀ (base : aspis_core.field.CM31) (e : U64),
      aspis_core.field.CM31.pow base e =
        aspis_core.field.CM31.pow_loop e base aspis_core.field.CM31.ONE := fun _ _ => rfl
  rw [hpow_def]
  obtain ⟨val, hpow, hval_c, hval_v⟩ := cm31_pow_loop_refines 64
    (U64.wrapping_add 1024#u64 (U64.wrapping_mul 4096#u64 (UScalar.cast .U64 r)))
    { a := 2#u32, b := 1268011823#u32 } aspis_core.field.CM31.ONE
    (by have := (U64.wrapping_add 1024#u64 (U64.wrapping_mul 4096#u64 (UScalar.cast .U64 r))).hBounds; exact this)
    hgc h1c
  rw [hpow]; simp only [bind_ok]
  have hfrom : ∀ (x : aspis_core.field.M31), CanonM31 x →
      aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31 x = ok x := by
    intro x hx
    unfold aspis_core.field.M31.Insts.Aspis_coreR0ScalarCodeField.from_m31
    have hp : aspis_core.field.P = 2147483647#u32 := by unfold aspis_core.field.P; rfl
    rw [hp]
    have hrem : x % 2147483647#u32 = ok x := by
      have hne : (2147483647#u32).val ≠ 0 := by decide
      obtain ⟨y, hy, hyv⟩ := I2.spec_to_ok29 (U32.rem_spec hne (x := x))
      have hyx : y = x := UScalar.eq_of_val_eq (by rw [hyv]; exact Nat.mod_eq_of_lt hx)
      rw [hy, hyx]
    rw [hrem]; simp only [bind_ok]
  rw [hfrom val.a hval_c.1, hfrom val.b hval_c.2]; simp only [bind_ok]
  refine ⟨{ x := val.a, y := val.b }, rfl, hval_c.1, hval_c.2, ?_⟩
  have h1abs : PVQM31.absCM31 aspis_core.field.CM31.ONE = 1 := by
    apply QuadraticAlgebra.ext
    · unfold PVQM31.absCM31 PVQM31.absM31 aspis_core.field.CM31.ONE; simp [QuadraticAlgebra.re_one]
    · unfold PVQM31.absCM31 PVQM31.absM31 aspis_core.field.CM31.ONE; simp [QuadraticAlgebra.im_one]
  have hgabs : PVQM31.absCM31 { a := 2#u32, b := 1268011823#u32 } = circleGen := by
    apply QuadraticAlgebra.ext <;> rfl
  rw [h1abs, one_mul, hgabs, hadd, hr_val] at hval_v
  unfold Native.queryPoint Native.circlePower
  have hre : PVQM31.absM31 val.a = (circleGen ^ (1024 + 4096 * Native.rev18 u.val)).re :=
    congrArg QuadraticAlgebra.re hval_v
  have him : PVQM31.absM31 val.b = (circleGen ^ (1024 + 4096 * Native.rev18 u.val)).im :=
    congrArg QuadraticAlgebra.im hval_v
  rw [hre, him]
  rfl

end PTOP.R2L.Glue
