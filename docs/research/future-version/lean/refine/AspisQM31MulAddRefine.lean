import AspisCM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- The emitted checked constant product succeeds, without an external hypothesis. -/
theorem qm31_mul_add_PP_value :
    aspis_core.field.QM31.mul_add.PP = Result.ok (4611686014132420609#u64) := by
  unfold aspis_core.field.QM31.mul_add.PP
  have hp : UScalar.cast .U64 aspis_core.field.P = 2147483647#u64 := by
    apply UScalar.val_eq_imp
    rw [U32.cast_U64_val_eq, emitted_P_val]
    rfl
  simp only [bind_lift, hp]
  rfl

/-- Pinned deployed mul_add; every scalar site is justified before composition. -/
theorem qm31_mul_add_refines (x : aspis_core.field.QM31) (y : aspis_core.field.QM31) (addend : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) (hadd : CanonQM31 addend) :
    ∃ z, aspis_core.field.QM31.mul_add x y addend = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * absQM31 y + absQM31 addend := by
  have canon_x_c0_a : x.c0.a.val ≤ 2147483646 := by
    have h := hx.1.1
    unfold CanonM31 P at h
    omega
  have canon_x_c0_b : x.c0.b.val ≤ 2147483646 := by
    have h := hx.1.2
    unfold CanonM31 P at h
    omega
  have canon_x_c1_a : x.c1.a.val ≤ 2147483646 := by
    have h := hx.2.1
    unfold CanonM31 P at h
    omega
  have canon_x_c1_b : x.c1.b.val ≤ 2147483646 := by
    have h := hx.2.2
    unfold CanonM31 P at h
    omega
  have canon_y_c0_a : y.c0.a.val ≤ 2147483646 := by
    have h := hy.1.1
    unfold CanonM31 P at h
    omega
  have canon_y_c0_b : y.c0.b.val ≤ 2147483646 := by
    have h := hy.1.2
    unfold CanonM31 P at h
    omega
  have canon_y_c1_a : y.c1.a.val ≤ 2147483646 := by
    have h := hy.2.1
    unfold CanonM31 P at h
    omega
  have canon_y_c1_b : y.c1.b.val ≤ 2147483646 := by
    have h := hy.2.2
    unfold CanonM31 P at h
    omega
  have canon_addend_c0_a : addend.c0.a.val ≤ 2147483646 := by
    have h := hadd.1.1
    unfold CanonM31 P at h
    omega
  have canon_addend_c0_b : addend.c0.b.val ≤ 2147483646 := by
    have h := hadd.1.2
    unfold CanonM31 P at h
    omega
  have canon_addend_c1_a : addend.c1.a.val ≤ 2147483646 := by
    have h := hadd.2.1
    unfold CanonM31 P at h
    omega
  have canon_addend_c1_b : addend.c1.b.val ≤ 2147483646 := by
    have h := hadd.2.2
    unfold CanonM31 P at h
    omega
  let p := UScalar.cast .U64 aspis_core.field.P
  have v_p : p.val = 2147483647 := by
    dsimp only [p]
    rw [U32.cast_U64_val_eq]
    exact emitted_P_val
  have e_p : (p.val : M31Exact) = 0 := by
    rw [v_p]
    exact ZMod.natCast_self P
  let a := UScalar.cast .U64 x.c0.a
  have v_a : a.val = x.c0.a.val := by
    dsimp only [a]
    rw [U32.cast_U64_val_eq]
  have e_a : (a.val : M31Exact) = absM31 x.c0.a := by
    rw [v_a]
    rfl
  let b := UScalar.cast .U64 x.c0.b
  have v_b : b.val = x.c0.b.val := by
    dsimp only [b]
    rw [U32.cast_U64_val_eq]
  have e_b : (b.val : M31Exact) = absM31 x.c0.b := by
    rw [v_b]
    rfl
  let c := UScalar.cast .U64 x.c1.a
  have v_c : c.val = x.c1.a.val := by
    dsimp only [c]
    rw [U32.cast_U64_val_eq]
  have e_c : (c.val : M31Exact) = absM31 x.c1.a := by
    rw [v_c]
    rfl
  let d := UScalar.cast .U64 x.c1.b
  have v_d : d.val = x.c1.b.val := by
    dsimp only [d]
    rw [U32.cast_U64_val_eq]
  have e_d : (d.val : M31Exact) = absM31 x.c1.b := by
    rw [v_d]
    rfl
  let e := UScalar.cast .U64 y.c0.a
  have v_e : e.val = y.c0.a.val := by
    dsimp only [e]
    rw [U32.cast_U64_val_eq]
  have e_e : (e.val : M31Exact) = absM31 y.c0.a := by
    rw [v_e]
    rfl
  let f := UScalar.cast .U64 y.c0.b
  have v_f : f.val = y.c0.b.val := by
    dsimp only [f]
    rw [U32.cast_U64_val_eq]
  have e_f : (f.val : M31Exact) = absM31 y.c0.b := by
    rw [v_f]
    rfl
  let g := UScalar.cast .U64 y.c1.a
  have v_g : g.val = y.c1.a.val := by
    dsimp only [g]
    rw [U32.cast_U64_val_eq]
  have e_g : (g.val : M31Exact) = absM31 y.c1.a := by
    rw [v_g]
    rfl
  let h := UScalar.cast .U64 y.c1.b
  have v_h : h.val = y.c1.b.val := by
    dsimp only [h]
    rw [U32.cast_U64_val_eq]
  have e_h : (h.val : M31Exact) = absM31 y.c1.b := by
    rw [v_h]
    rfl
  let i8 := U64.wrapping_mul c g
  have product_i8 : c.val * g.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2111: mul no-wrap/no-underflow.
  have site_i8 : c.val * g.val < 18446744073709551616 := by omega
  have v_i8 : i8.val = c.val * g.val := by
    exact u64_mul_no_wrap c g site_i8
  have e_i8 : (i8.val : M31Exact) = (absM31 x.c1.a * absM31 y.c1.a) := by
    rw [v_i8, Nat.cast_mul, e_c, e_g]
  let i9 : U64 := 4611686014132420609#u64
  have v_i9 : i9.val = 4611686014132420609 := by rfl
  have e_i9 : (i9.val : M31Exact) = 0 := by
    rw [v_i9]
    change ((P * P : Nat) : M31Exact) = 0
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  let i10 := U64.wrapping_add i8 i9
  -- S1 verifier:2113: add no-wrap/no-underflow.
  have site_i10 : i8.val + i9.val < 18446744073709551616 := by omega
  have v_i10 : i10.val = i8.val + i9.val := by
    exact u64_add_no_wrap i8 i9 site_i10
  have e_i10 : (i10.val : M31Exact) = ((absM31 x.c1.a * absM31 y.c1.a) + 0) := by
    rw [v_i10, Nat.cast_add, e_i8, e_i9]
  let i11 := U64.wrapping_mul d h
  have product_i11 : d.val * h.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2114: mul no-wrap/no-underflow.
  have site_i11 : d.val * h.val < 18446744073709551616 := by omega
  have v_i11 : i11.val = d.val * h.val := by
    exact u64_mul_no_wrap d h site_i11
  have e_i11 : (i11.val : M31Exact) = (absM31 x.c1.b * absM31 y.c1.b) := by
    rw [v_i11, Nat.cast_mul, e_d, e_h]
  let i12 := U64.wrapping_sub i10 i11
  -- S1 verifier:2115: sub no-wrap/no-underflow.
  have site_i12 : i11.val ≤ i10.val := by omega
  have v_i12 : i12.val = i10.val - i11.val := by
    exact u64_sub_no_wrap i10 i11 site_i12
  have e_i12 : (i12.val : M31Exact) = (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)) := by
    rw [v_i12, Nat.cast_sub site_i12, e_i10, e_i11]
  let u := U64.wrapping_add
    (i12 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr i12 31#u32)
  have v_u : u.val = mersenneFold i12.val := reduce_first_no_wrap i12
  have bound_u : u.val ≤ 6442450941 := by
    rw [v_u]
    apply mersenneFold_twoPP_bound
    omega
  have e_u : (u.val : M31Exact) = (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)) := by
    rw [v_u, mersenneFold_residue, e_i12]
  let i13 := U64.wrapping_mul c h
  have product_i13 : c.val * h.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2119: mul no-wrap/no-underflow.
  have site_i13 : c.val * h.val < 18446744073709551616 := by omega
  have v_i13 : i13.val = c.val * h.val := by
    exact u64_mul_no_wrap c h site_i13
  have e_i13 : (i13.val : M31Exact) = (absM31 x.c1.a * absM31 y.c1.b) := by
    rw [v_i13, Nat.cast_mul, e_c, e_h]
  let i14 := U64.wrapping_mul d g
  have product_i14 : d.val * g.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2120: mul no-wrap/no-underflow.
  have site_i14 : d.val * g.val < 18446744073709551616 := by omega
  have v_i14 : i14.val = d.val * g.val := by
    exact u64_mul_no_wrap d g site_i14
  have e_i14 : (i14.val : M31Exact) = (absM31 x.c1.b * absM31 y.c1.a) := by
    rw [v_i14, Nat.cast_mul, e_d, e_g]
  let i15 := U64.wrapping_add i13 i14
  -- S1 verifier:2121: add no-wrap/no-underflow.
  have site_i15 : i13.val + i14.val < 18446744073709551616 := by omega
  have v_i15 : i15.val = i13.val + i14.val := by
    exact u64_add_no_wrap i13 i14 site_i15
  have e_i15 : (i15.val : M31Exact) = ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a)) := by
    rw [v_i15, Nat.cast_add, e_i13, e_i14]
  let v := U64.wrapping_add
    (i15 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr i15 31#u32)
  have v_v : v.val = mersenneFold i15.val := reduce_first_no_wrap i15
  have bound_v : v.val ≤ 6442450941 := by
    rw [v_v]
    apply mersenneFold_twoPP_bound
    omega
  have e_v : (v.val : M31Exact) = ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a)) := by
    rw [v_v, mersenneFold_residue, e_i15]
  let i16 := U64.wrapping_mul a e
  have product_i16 : a.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2125: mul no-wrap/no-underflow.
  have site_i16 : a.val * e.val < 18446744073709551616 := by omega
  have v_i16 : i16.val = a.val * e.val := by
    exact u64_mul_no_wrap a e site_i16
  have e_i16 : (i16.val : M31Exact) = (absM31 x.c0.a * absM31 y.c0.a) := by
    rw [v_i16, Nat.cast_mul, e_a, e_e]
  let i17 := U64.wrapping_add i16 i9
  -- S1 verifier:2126: add no-wrap/no-underflow.
  have site_i17 : i16.val + i9.val < 18446744073709551616 := by omega
  have v_i17 : i17.val = i16.val + i9.val := by
    exact u64_add_no_wrap i16 i9 site_i17
  have e_i17 : (i17.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c0.a) + 0) := by
    rw [v_i17, Nat.cast_add, e_i16, e_i9]
  let i18 := U64.wrapping_mul b f
  have product_i18 : b.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2127: mul no-wrap/no-underflow.
  have site_i18 : b.val * f.val < 18446744073709551616 := by omega
  have v_i18 : i18.val = b.val * f.val := by
    exact u64_mul_no_wrap b f site_i18
  have e_i18 : (i18.val : M31Exact) = (absM31 x.c0.b * absM31 y.c0.b) := by
    rw [v_i18, Nat.cast_mul, e_b, e_f]
  let i19 := U64.wrapping_sub i17 i18
  -- S1 verifier:2128: sub no-wrap/no-underflow.
  have site_i19 : i18.val ≤ i17.val := by omega
  have v_i19 : i19.val = i17.val - i18.val := by
    exact u64_sub_no_wrap i17 i18 site_i19
  have e_i19 : (i19.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) := by
    rw [v_i19, Nat.cast_sub site_i19, e_i17, e_i18]
  let i20 := U64.wrapping_mul 2#u64 u
  -- S1 verifier:2129: mul no-wrap/no-underflow.
  have site_i20 : 2 * u.val < 18446744073709551616 := by omega
  have v_i20 : i20.val = 2 * u.val := by
    exact u64_mul_no_wrap 2#u64 u site_i20
  have e_i20 : (i20.val : M31Exact) = (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) := by
    rw [v_i20, Nat.cast_mul, e_u]
    rfl
  let i21 := U64.wrapping_add i19 i20
  -- S1 verifier:2130: add no-wrap/no-underflow.
  have site_i21 : i19.val + i20.val < 18446744073709551616 := by omega
  have v_i21 : i21.val = i19.val + i20.val := by
    exact u64_add_no_wrap i19 i20 site_i21
  have e_i21 : (i21.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) := by
    rw [v_i21, Nat.cast_add, e_i19, e_i20]
  let i22 := U64.wrapping_mul 3#u64 p
  -- S1 verifier:2131: mul no-wrap/no-underflow.
  have site_i22 : 3 * p.val < 18446744073709551616 := by omega
  have v_i22 : i22.val = 3 * p.val := by
    exact u64_mul_no_wrap 3#u64 p site_i22
  have e_i22 : (i22.val : M31Exact) = (3 * 0) := by
    rw [v_i22, Nat.cast_mul, e_p]
    rfl
  let i23 := U64.wrapping_add i21 i22
  -- S1 verifier:2132: add no-wrap/no-underflow.
  have site_i23 : i21.val + i22.val < 18446744073709551616 := by omega
  have v_i23 : i23.val = i21.val + i22.val := by
    exact u64_add_no_wrap i21 i22 site_i23
  have e_i23 : (i23.val : M31Exact) = (((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) + (3 * 0)) := by
    rw [v_i23, Nat.cast_add, e_i21, e_i22]
  let i24 := U64.wrapping_sub i23 v
  -- S1 verifier:2133: sub no-wrap/no-underflow.
  have site_i24 : v.val ≤ i23.val := by omega
  have v_i24 : i24.val = i23.val - v.val := by
    exact u64_sub_no_wrap i23 v site_i24
  have e_i24 : (i24.val : M31Exact) = ((((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) + (3 * 0)) - ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a))) := by
    rw [v_i24, Nat.cast_sub site_i24, e_i23, e_v]
  let i26 := UScalar.cast .U64 addend.c0.a
  have v_i26 : i26.val = addend.c0.a.val := by
    dsimp only [i26]
    rw [U32.cast_U64_val_eq]
  have e_i26 : (i26.val : M31Exact) = absM31 addend.c0.a := by
    rw [v_i26]
    rfl
  let i27 := U64.wrapping_add i24 i26
  -- S1 verifier:2136: add no-wrap/no-underflow.
  have site_i27 : i24.val + i26.val < 18446744073709551616 := by omega
  have v_i27 : i27.val = i24.val + i26.val := by
    exact u64_add_no_wrap i24 i26 site_i27
  have e_i27 : (i27.val : M31Exact) = (((((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) + (3 * 0)) - ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a))) + absM31 addend.c0.a) := by
    rw [v_i27, Nat.cast_add, e_i24, e_i26]
  obtain ⟨i28, h_i28, c_i28, e_i28⟩ := reduce_u64_refines i27
  rw [e_i27] at e_i28
  let i29 := U64.wrapping_mul a f
  have product_i29 : a.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2138: mul no-wrap/no-underflow.
  have site_i29 : a.val * f.val < 18446744073709551616 := by omega
  have v_i29 : i29.val = a.val * f.val := by
    exact u64_mul_no_wrap a f site_i29
  have e_i29 : (i29.val : M31Exact) = (absM31 x.c0.a * absM31 y.c0.b) := by
    rw [v_i29, Nat.cast_mul, e_a, e_f]
  let i30 := U64.wrapping_mul b e
  have product_i30 : b.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2139: mul no-wrap/no-underflow.
  have site_i30 : b.val * e.val < 18446744073709551616 := by omega
  have v_i30 : i30.val = b.val * e.val := by
    exact u64_mul_no_wrap b e site_i30
  have e_i30 : (i30.val : M31Exact) = (absM31 x.c0.b * absM31 y.c0.a) := by
    rw [v_i30, Nat.cast_mul, e_b, e_e]
  let i31 := U64.wrapping_add i29 i30
  -- S1 verifier:2140: add no-wrap/no-underflow.
  have site_i31 : i29.val + i30.val < 18446744073709551616 := by omega
  have v_i31 : i31.val = i29.val + i30.val := by
    exact u64_add_no_wrap i29 i30 site_i31
  have e_i31 : (i31.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) := by
    rw [v_i31, Nat.cast_add, e_i29, e_i30]
  let i32 := U64.wrapping_add i31 u
  -- S1 verifier:2141: add no-wrap/no-underflow.
  have site_i32 : i31.val + u.val < 18446744073709551616 := by omega
  have v_i32 : i32.val = i31.val + u.val := by
    exact u64_add_no_wrap i31 u site_i32
  have e_i32 : (i32.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) + (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) := by
    rw [v_i32, Nat.cast_add, e_i31, e_u]
  let i33 := U64.wrapping_mul 2#u64 v
  -- S1 verifier:2142: mul no-wrap/no-underflow.
  have site_i33 : 2 * v.val < 18446744073709551616 := by omega
  have v_i33 : i33.val = 2 * v.val := by
    exact u64_mul_no_wrap 2#u64 v site_i33
  have e_i33 : (i33.val : M31Exact) = (2 * ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a))) := by
    rw [v_i33, Nat.cast_mul, e_v]
    rfl
  let i34 := U64.wrapping_add i32 i33
  -- S1 verifier:2143: add no-wrap/no-underflow.
  have site_i34 : i32.val + i33.val < 18446744073709551616 := by omega
  have v_i34 : i34.val = i32.val + i33.val := by
    exact u64_add_no_wrap i32 i33 site_i34
  have e_i34 : (i34.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) + (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) + (2 * ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a)))) := by
    rw [v_i34, Nat.cast_add, e_i32, e_i33]
  let i36 := UScalar.cast .U64 addend.c0.b
  have v_i36 : i36.val = addend.c0.b.val := by
    dsimp only [i36]
    rw [U32.cast_U64_val_eq]
  have e_i36 : (i36.val : M31Exact) = absM31 addend.c0.b := by
    rw [v_i36]
    rfl
  let i37 := U64.wrapping_add i34 i36
  -- S1 verifier:2146: add no-wrap/no-underflow.
  have site_i37 : i34.val + i36.val < 18446744073709551616 := by omega
  have v_i37 : i37.val = i34.val + i36.val := by
    exact u64_add_no_wrap i34 i36 site_i37
  have e_i37 : (i37.val : M31Exact) = (((((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) + (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) + (2 * ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a)))) + absM31 addend.c0.b) := by
    rw [v_i37, Nat.cast_add, e_i34, e_i36]
  obtain ⟨i38, h_i38, c_i38, e_i38⟩ := reduce_u64_refines i37
  rw [e_i37] at e_i38
  let i39 := U64.wrapping_mul a g
  have product_i39 : a.val * g.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2148: mul no-wrap/no-underflow.
  have site_i39 : a.val * g.val < 18446744073709551616 := by omega
  have v_i39 : i39.val = a.val * g.val := by
    exact u64_mul_no_wrap a g site_i39
  have e_i39 : (i39.val : M31Exact) = (absM31 x.c0.a * absM31 y.c1.a) := by
    rw [v_i39, Nat.cast_mul, e_a, e_g]
  let i40 := U64.wrapping_mul c e
  have product_i40 : c.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2149: mul no-wrap/no-underflow.
  have site_i40 : c.val * e.val < 18446744073709551616 := by omega
  have v_i40 : i40.val = c.val * e.val := by
    exact u64_mul_no_wrap c e site_i40
  have e_i40 : (i40.val : M31Exact) = (absM31 x.c1.a * absM31 y.c0.a) := by
    rw [v_i40, Nat.cast_mul, e_c, e_e]
  let i41 := U64.wrapping_add i39 i40
  -- S1 verifier:2150: add no-wrap/no-underflow.
  have site_i41 : i39.val + i40.val < 18446744073709551616 := by omega
  have v_i41 : i41.val = i39.val + i40.val := by
    exact u64_add_no_wrap i39 i40 site_i41
  have e_i41 : (i41.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) := by
    rw [v_i41, Nat.cast_add, e_i39, e_i40]
  let i42 := U64.wrapping_mul 2#u64 i9
  -- S1 verifier:2151: mul no-wrap/no-underflow.
  have site_i42 : 2 * i9.val < 18446744073709551616 := by omega
  have v_i42 : i42.val = 2 * i9.val := by
    exact u64_mul_no_wrap 2#u64 i9 site_i42
  have e_i42 : (i42.val : M31Exact) = (2 * 0) := by
    rw [v_i42, Nat.cast_mul, e_i9]
    rfl
  let i43 := U64.wrapping_add i41 i42
  -- S1 verifier:2152: add no-wrap/no-underflow.
  have site_i43 : i41.val + i42.val < 18446744073709551616 := by omega
  have v_i43 : i43.val = i41.val + i42.val := by
    exact u64_add_no_wrap i41 i42 site_i43
  have e_i43 : (i43.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) := by
    rw [v_i43, Nat.cast_add, e_i41, e_i42]
  let i44 := U64.wrapping_mul b h
  have product_i44 : b.val * h.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2153: mul no-wrap/no-underflow.
  have site_i44 : b.val * h.val < 18446744073709551616 := by omega
  have v_i44 : i44.val = b.val * h.val := by
    exact u64_mul_no_wrap b h site_i44
  have e_i44 : (i44.val : M31Exact) = (absM31 x.c0.b * absM31 y.c1.b) := by
    rw [v_i44, Nat.cast_mul, e_b, e_h]
  let i45 := U64.wrapping_sub i43 i44
  -- S1 verifier:2154: sub no-wrap/no-underflow.
  have site_i45 : i44.val ≤ i43.val := by omega
  have v_i45 : i45.val = i43.val - i44.val := by
    exact u64_sub_no_wrap i43 i44 site_i45
  have e_i45 : (i45.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) - (absM31 x.c0.b * absM31 y.c1.b)) := by
    rw [v_i45, Nat.cast_sub site_i45, e_i43, e_i44]
  let i46 := U64.wrapping_mul d f
  have product_i46 : d.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2155: mul no-wrap/no-underflow.
  have site_i46 : d.val * f.val < 18446744073709551616 := by omega
  have v_i46 : i46.val = d.val * f.val := by
    exact u64_mul_no_wrap d f site_i46
  have e_i46 : (i46.val : M31Exact) = (absM31 x.c1.b * absM31 y.c0.b) := by
    rw [v_i46, Nat.cast_mul, e_d, e_f]
  let i47 := U64.wrapping_sub i45 i46
  -- S1 verifier:2156: sub no-wrap/no-underflow.
  have site_i47 : i46.val ≤ i45.val := by omega
  have v_i47 : i47.val = i45.val - i46.val := by
    exact u64_sub_no_wrap i45 i46 site_i47
  have e_i47 : (i47.val : M31Exact) = (((((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) - (absM31 x.c0.b * absM31 y.c1.b)) - (absM31 x.c1.b * absM31 y.c0.b)) := by
    rw [v_i47, Nat.cast_sub site_i47, e_i45, e_i46]
  let i49 := UScalar.cast .U64 addend.c1.a
  have v_i49 : i49.val = addend.c1.a.val := by
    dsimp only [i49]
    rw [U32.cast_U64_val_eq]
  have e_i49 : (i49.val : M31Exact) = absM31 addend.c1.a := by
    rw [v_i49]
    rfl
  let i50 := U64.wrapping_add i47 i49
  -- S1 verifier:2159: add no-wrap/no-underflow.
  have site_i50 : i47.val + i49.val < 18446744073709551616 := by omega
  have v_i50 : i50.val = i47.val + i49.val := by
    exact u64_add_no_wrap i47 i49 site_i50
  have e_i50 : (i50.val : M31Exact) = ((((((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) - (absM31 x.c0.b * absM31 y.c1.b)) - (absM31 x.c1.b * absM31 y.c0.b)) + absM31 addend.c1.a) := by
    rw [v_i50, Nat.cast_add, e_i47, e_i49]
  obtain ⟨i51, h_i51, c_i51, e_i51⟩ := reduce_u64_refines i50
  rw [e_i50] at e_i51
  let i52 := U64.wrapping_mul a h
  have product_i52 : a.val * h.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2161: mul no-wrap/no-underflow.
  have site_i52 : a.val * h.val < 18446744073709551616 := by omega
  have v_i52 : i52.val = a.val * h.val := by
    exact u64_mul_no_wrap a h site_i52
  have e_i52 : (i52.val : M31Exact) = (absM31 x.c0.a * absM31 y.c1.b) := by
    rw [v_i52, Nat.cast_mul, e_a, e_h]
  let i53 := U64.wrapping_mul b g
  have product_i53 : b.val * g.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2162: mul no-wrap/no-underflow.
  have site_i53 : b.val * g.val < 18446744073709551616 := by omega
  have v_i53 : i53.val = b.val * g.val := by
    exact u64_mul_no_wrap b g site_i53
  have e_i53 : (i53.val : M31Exact) = (absM31 x.c0.b * absM31 y.c1.a) := by
    rw [v_i53, Nat.cast_mul, e_b, e_g]
  let i54 := U64.wrapping_add i52 i53
  -- S1 verifier:2163: add no-wrap/no-underflow.
  have site_i54 : i52.val + i53.val < 18446744073709551616 := by omega
  have v_i54 : i54.val = i52.val + i53.val := by
    exact u64_add_no_wrap i52 i53 site_i54
  have e_i54 : (i54.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) := by
    rw [v_i54, Nat.cast_add, e_i52, e_i53]
  let i55 := U64.wrapping_mul c f
  have product_i55 : c.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2164: mul no-wrap/no-underflow.
  have site_i55 : c.val * f.val < 18446744073709551616 := by omega
  have v_i55 : i55.val = c.val * f.val := by
    exact u64_mul_no_wrap c f site_i55
  have e_i55 : (i55.val : M31Exact) = (absM31 x.c1.a * absM31 y.c0.b) := by
    rw [v_i55, Nat.cast_mul, e_c, e_f]
  let i56 := U64.wrapping_add i54 i55
  -- S1 verifier:2165: add no-wrap/no-underflow.
  have site_i56 : i54.val + i55.val < 18446744073709551616 := by omega
  have v_i56 : i56.val = i54.val + i55.val := by
    exact u64_add_no_wrap i54 i55 site_i56
  have e_i56 : (i56.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) + (absM31 x.c1.a * absM31 y.c0.b)) := by
    rw [v_i56, Nat.cast_add, e_i54, e_i55]
  let i57 := U64.wrapping_mul d e
  have product_i57 : d.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:2166: mul no-wrap/no-underflow.
  have site_i57 : d.val * e.val < 18446744073709551616 := by omega
  have v_i57 : i57.val = d.val * e.val := by
    exact u64_mul_no_wrap d e site_i57
  have e_i57 : (i57.val : M31Exact) = (absM31 x.c1.b * absM31 y.c0.a) := by
    rw [v_i57, Nat.cast_mul, e_d, e_e]
  let i58 := U64.wrapping_add i56 i57
  -- S1 verifier:2167: add no-wrap/no-underflow.
  have site_i58 : i56.val + i57.val < 18446744073709551616 := by omega
  have v_i58 : i58.val = i56.val + i57.val := by
    exact u64_add_no_wrap i56 i57 site_i58
  have e_i58 : (i58.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) + (absM31 x.c1.a * absM31 y.c0.b)) + (absM31 x.c1.b * absM31 y.c0.a)) := by
    rw [v_i58, Nat.cast_add, e_i56, e_i57]
  let i60 := UScalar.cast .U64 addend.c1.b
  have v_i60 : i60.val = addend.c1.b.val := by
    dsimp only [i60]
    rw [U32.cast_U64_val_eq]
  have e_i60 : (i60.val : M31Exact) = absM31 addend.c1.b := by
    rw [v_i60]
    rfl
  let i61 := U64.wrapping_add i58 i60
  -- S1 verifier:2170: add no-wrap/no-underflow.
  have site_i61 : i58.val + i60.val < 18446744073709551616 := by omega
  have v_i61 : i61.val = i58.val + i60.val := by
    exact u64_add_no_wrap i58 i60 site_i61
  have e_i61 : (i61.val : M31Exact) = (((((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) + (absM31 x.c1.a * absM31 y.c0.b)) + (absM31 x.c1.b * absM31 y.c0.a)) + absM31 addend.c1.b) := by
    rw [v_i61, Nat.cast_add, e_i58, e_i60]
  obtain ⟨i62, h_i62, c_i62, e_i62⟩ := reduce_u64_refines i61
  rw [e_i61] at e_i62
  refine ⟨{ c0 := { a := i28, b := i38 }, c1 := { a := i51, b := i62 } }, ?_, ⟨⟨c_i28, c_i38⟩, ⟨c_i51, c_i62⟩⟩, ?_⟩
  · simp only [aspis_core.field.QM31.mul_add, bind_lift, qm31_mul_add_PP_value, aspis_core.field.QM31.mul_add.closure.Insts.CoreOpsFunctionFnTupleU64U64.call, bind_ok]
    change (do
      let r_i28 ← aspis_core.field.reduce_u64 i27
      let r_i38 ← aspis_core.field.reduce_u64 i37
      let r_i51 ← aspis_core.field.reduce_u64 i50
      let r_i62 ← aspis_core.field.reduce_u64 i61
      Result.ok ({ c0 := { a := r_i28, b := r_i38 }, c1 := { a := r_i51, b := r_i62 } } : aspis_core.field.QM31)) = _
    simp only [h_i28, h_i38, h_i51, h_i62, bind_tc_ok]
  · simp only [absM31] at e_i28 e_i38 e_i51 e_i62
    ext <;> simp [absQM31, absCM31, e_i28, e_i38, e_i51, e_i62, absM31] <;> ring

#print axioms qm31_mul_add_PP_value
#print axioms qm31_mul_add_refines
end AspisRefine
