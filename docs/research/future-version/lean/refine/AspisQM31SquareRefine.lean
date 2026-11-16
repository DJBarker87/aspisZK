import AspisCM31MulRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- The emitted checked constant product succeeds, without an external hypothesis. -/
theorem qm31_square_PP_value :
    aspis_core.field.QM31.square.PP = Result.ok (4611686014132420609#u64) := by
  unfold aspis_core.field.QM31.square.PP
  have hp : UScalar.cast .U64 aspis_core.field.P = 2147483647#u64 := by
    apply UScalar.val_eq_imp
    rw [U32.cast_U64_val_eq, emitted_P_val]
    rfl
  simp only [bind_lift, hp]
  rfl

/-- Pinned deployed square; every scalar site is justified before composition. -/
theorem qm31_square_refines (x : aspis_core.field.QM31)
    (hx : CanonQM31 x) :
    ∃ z, aspis_core.field.QM31.square x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x ^ 2 := by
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
  let i4 := U64.wrapping_mul c c
  have product_i4 : c.val * c.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:515: mul no-wrap/no-underflow.
  have site_i4 : c.val * c.val < 18446744073709551616 := by omega
  have v_i4 : i4.val = c.val * c.val := by
    exact u64_mul_no_wrap c c site_i4
  have e_i4 : (i4.val : M31Exact) = (absM31 x.c1.a * absM31 x.c1.a) := by
    rw [v_i4, Nat.cast_mul, e_c]
  let i5 : U64 := 4611686014132420609#u64
  have v_i5 : i5.val = 4611686014132420609 := by rfl
  have e_i5 : (i5.val : M31Exact) = 0 := by
    rw [v_i5]
    change ((P * P : Nat) : M31Exact) = 0
    rw [Nat.cast_mul, ZMod.natCast_self, zero_mul]
  let i6 := U64.wrapping_add i4 i5
  -- S1 verifier:517: add no-wrap/no-underflow.
  have site_i6 : i4.val + i5.val < 18446744073709551616 := by omega
  have v_i6 : i6.val = i4.val + i5.val := by
    exact u64_add_no_wrap i4 i5 site_i6
  have e_i6 : (i6.val : M31Exact) = ((absM31 x.c1.a * absM31 x.c1.a) + 0) := by
    rw [v_i6, Nat.cast_add, e_i4, e_i5]
  let i7 := U64.wrapping_mul d d
  have product_i7 : d.val * d.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:518: mul no-wrap/no-underflow.
  have site_i7 : d.val * d.val < 18446744073709551616 := by omega
  have v_i7 : i7.val = d.val * d.val := by
    exact u64_mul_no_wrap d d site_i7
  have e_i7 : (i7.val : M31Exact) = (absM31 x.c1.b * absM31 x.c1.b) := by
    rw [v_i7, Nat.cast_mul, e_d]
  let i8 := U64.wrapping_sub i6 i7
  -- S1 verifier:519: sub no-wrap/no-underflow.
  have site_i8 : i7.val ≤ i6.val := by omega
  have v_i8 : i8.val = i6.val - i7.val := by
    exact u64_sub_no_wrap i6 i7 site_i8
  have e_i8 : (i8.val : M31Exact) = (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b)) := by
    rw [v_i8, Nat.cast_sub site_i8, e_i6, e_i7]
  let u := U64.wrapping_add
    (i8 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr i8 31#u32)
  have v_u : u.val = mersenneFold i8.val := reduce_first_no_wrap i8
  have bound_u : u.val ≤ 6442450941 := by
    rw [v_u]
    apply mersenneFold_twoPP_bound
    omega
  have e_u : (u.val : M31Exact) = (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b)) := by
    rw [v_u, mersenneFold_residue, e_i8]
  let i9 := U64.wrapping_mul c d
  have product_i9 : c.val * d.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:523: mul no-wrap/no-underflow.
  have site_i9 : c.val * d.val < 18446744073709551616 := by omega
  have v_i9 : i9.val = c.val * d.val := by
    exact u64_mul_no_wrap c d site_i9
  have e_i9 : (i9.val : M31Exact) = (absM31 x.c1.a * absM31 x.c1.b) := by
    rw [v_i9, Nat.cast_mul, e_c, e_d]
  let i10 := U64.wrapping_mul 2#u64 i9
  -- S1 verifier:524: mul no-wrap/no-underflow.
  have site_i10 : 2 * i9.val < 18446744073709551616 := by omega
  have v_i10 : i10.val = 2 * i9.val := by
    exact u64_mul_no_wrap 2#u64 i9 site_i10
  have e_i10 : (i10.val : M31Exact) = (2 * (absM31 x.c1.a * absM31 x.c1.b)) := by
    rw [v_i10, Nat.cast_mul, e_i9]
    rfl
  let v := U64.wrapping_add
    (i10 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr i10 31#u32)
  have v_v : v.val = mersenneFold i10.val := reduce_first_no_wrap i10
  have bound_v : v.val ≤ 6442450941 := by
    rw [v_v]
    apply mersenneFold_twoPP_bound
    omega
  have e_v : (v.val : M31Exact) = (2 * (absM31 x.c1.a * absM31 x.c1.b)) := by
    rw [v_v, mersenneFold_residue, e_i10]
  let i11 := U64.wrapping_mul a a
  have product_i11 : a.val * a.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:528: mul no-wrap/no-underflow.
  have site_i11 : a.val * a.val < 18446744073709551616 := by omega
  have v_i11 : i11.val = a.val * a.val := by
    exact u64_mul_no_wrap a a site_i11
  have e_i11 : (i11.val : M31Exact) = (absM31 x.c0.a * absM31 x.c0.a) := by
    rw [v_i11, Nat.cast_mul, e_a]
  let i12 := U64.wrapping_add i11 i5
  -- S1 verifier:529: add no-wrap/no-underflow.
  have site_i12 : i11.val + i5.val < 18446744073709551616 := by omega
  have v_i12 : i12.val = i11.val + i5.val := by
    exact u64_add_no_wrap i11 i5 site_i12
  have e_i12 : (i12.val : M31Exact) = ((absM31 x.c0.a * absM31 x.c0.a) + 0) := by
    rw [v_i12, Nat.cast_add, e_i11, e_i5]
  let i13 := U64.wrapping_mul b b
  have product_i13 : b.val * b.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:530: mul no-wrap/no-underflow.
  have site_i13 : b.val * b.val < 18446744073709551616 := by omega
  have v_i13 : i13.val = b.val * b.val := by
    exact u64_mul_no_wrap b b site_i13
  have e_i13 : (i13.val : M31Exact) = (absM31 x.c0.b * absM31 x.c0.b) := by
    rw [v_i13, Nat.cast_mul, e_b]
  let i14 := U64.wrapping_sub i12 i13
  -- S1 verifier:531: sub no-wrap/no-underflow.
  have site_i14 : i13.val ≤ i12.val := by omega
  have v_i14 : i14.val = i12.val - i13.val := by
    exact u64_sub_no_wrap i12 i13 site_i14
  have e_i14 : (i14.val : M31Exact) = (((absM31 x.c0.a * absM31 x.c0.a) + 0) - (absM31 x.c0.b * absM31 x.c0.b)) := by
    rw [v_i14, Nat.cast_sub site_i14, e_i12, e_i13]
  let i15 := U64.wrapping_mul 2#u64 u
  -- S1 verifier:532: mul no-wrap/no-underflow.
  have site_i15 : 2 * u.val < 18446744073709551616 := by omega
  have v_i15 : i15.val = 2 * u.val := by
    exact u64_mul_no_wrap 2#u64 u site_i15
  have e_i15 : (i15.val : M31Exact) = (2 * (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b))) := by
    rw [v_i15, Nat.cast_mul, e_u]
    rfl
  let i16 := U64.wrapping_add i14 i15
  -- S1 verifier:533: add no-wrap/no-underflow.
  have site_i16 : i14.val + i15.val < 18446744073709551616 := by omega
  have v_i16 : i16.val = i14.val + i15.val := by
    exact u64_add_no_wrap i14 i15 site_i16
  have e_i16 : (i16.val : M31Exact) = ((((absM31 x.c0.a * absM31 x.c0.a) + 0) - (absM31 x.c0.b * absM31 x.c0.b)) + (2 * (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b)))) := by
    rw [v_i16, Nat.cast_add, e_i14, e_i15]
  let i17 := U64.wrapping_mul 3#u64 p
  -- S1 verifier:534: mul no-wrap/no-underflow.
  have site_i17 : 3 * p.val < 18446744073709551616 := by omega
  have v_i17 : i17.val = 3 * p.val := by
    exact u64_mul_no_wrap 3#u64 p site_i17
  have e_i17 : (i17.val : M31Exact) = (3 * 0) := by
    rw [v_i17, Nat.cast_mul, e_p]
    rfl
  let i18 := U64.wrapping_add i16 i17
  -- S1 verifier:535: add no-wrap/no-underflow.
  have site_i18 : i16.val + i17.val < 18446744073709551616 := by omega
  have v_i18 : i18.val = i16.val + i17.val := by
    exact u64_add_no_wrap i16 i17 site_i18
  have e_i18 : (i18.val : M31Exact) = (((((absM31 x.c0.a * absM31 x.c0.a) + 0) - (absM31 x.c0.b * absM31 x.c0.b)) + (2 * (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b)))) + (3 * 0)) := by
    rw [v_i18, Nat.cast_add, e_i16, e_i17]
  let i19 := U64.wrapping_sub i18 v
  -- S1 verifier:536: sub no-wrap/no-underflow.
  have site_i19 : v.val ≤ i18.val := by omega
  have v_i19 : i19.val = i18.val - v.val := by
    exact u64_sub_no_wrap i18 v site_i19
  have e_i19 : (i19.val : M31Exact) = ((((((absM31 x.c0.a * absM31 x.c0.a) + 0) - (absM31 x.c0.b * absM31 x.c0.b)) + (2 * (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b)))) + (3 * 0)) - (2 * (absM31 x.c1.a * absM31 x.c1.b))) := by
    rw [v_i19, Nat.cast_sub site_i19, e_i18, e_v]
  obtain ⟨i20, h_i20, c_i20, e_i20⟩ := reduce_u64_refines i19
  rw [e_i19] at e_i20
  let i21 := U64.wrapping_mul a b
  have product_i21 : a.val * b.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:538: mul no-wrap/no-underflow.
  have site_i21 : a.val * b.val < 18446744073709551616 := by omega
  have v_i21 : i21.val = a.val * b.val := by
    exact u64_mul_no_wrap a b site_i21
  have e_i21 : (i21.val : M31Exact) = (absM31 x.c0.a * absM31 x.c0.b) := by
    rw [v_i21, Nat.cast_mul, e_a, e_b]
  let i22 := U64.wrapping_mul 2#u64 i21
  -- S1 verifier:539: mul no-wrap/no-underflow.
  have site_i22 : 2 * i21.val < 18446744073709551616 := by omega
  have v_i22 : i22.val = 2 * i21.val := by
    exact u64_mul_no_wrap 2#u64 i21 site_i22
  have e_i22 : (i22.val : M31Exact) = (2 * (absM31 x.c0.a * absM31 x.c0.b)) := by
    rw [v_i22, Nat.cast_mul, e_i21]
    rfl
  let i23 := U64.wrapping_add i22 u
  -- S1 verifier:540: add no-wrap/no-underflow.
  have site_i23 : i22.val + u.val < 18446744073709551616 := by omega
  have v_i23 : i23.val = i22.val + u.val := by
    exact u64_add_no_wrap i22 u site_i23
  have e_i23 : (i23.val : M31Exact) = ((2 * (absM31 x.c0.a * absM31 x.c0.b)) + (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b))) := by
    rw [v_i23, Nat.cast_add, e_i22, e_u]
  let i24 := U64.wrapping_mul 2#u64 v
  -- S1 verifier:541: mul no-wrap/no-underflow.
  have site_i24 : 2 * v.val < 18446744073709551616 := by omega
  have v_i24 : i24.val = 2 * v.val := by
    exact u64_mul_no_wrap 2#u64 v site_i24
  have e_i24 : (i24.val : M31Exact) = (2 * (2 * (absM31 x.c1.a * absM31 x.c1.b))) := by
    rw [v_i24, Nat.cast_mul, e_v]
    rfl
  let i25 := U64.wrapping_add i23 i24
  -- S1 verifier:542: add no-wrap/no-underflow.
  have site_i25 : i23.val + i24.val < 18446744073709551616 := by omega
  have v_i25 : i25.val = i23.val + i24.val := by
    exact u64_add_no_wrap i23 i24 site_i25
  have e_i25 : (i25.val : M31Exact) = (((2 * (absM31 x.c0.a * absM31 x.c0.b)) + (((absM31 x.c1.a * absM31 x.c1.a) + 0) - (absM31 x.c1.b * absM31 x.c1.b))) + (2 * (2 * (absM31 x.c1.a * absM31 x.c1.b)))) := by
    rw [v_i25, Nat.cast_add, e_i23, e_i24]
  obtain ⟨i26, h_i26, c_i26, e_i26⟩ := reduce_u64_refines i25
  rw [e_i25] at e_i26
  let i27 := U64.wrapping_mul a c
  have product_i27 : a.val * c.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:544: mul no-wrap/no-underflow.
  have site_i27 : a.val * c.val < 18446744073709551616 := by omega
  have v_i27 : i27.val = a.val * c.val := by
    exact u64_mul_no_wrap a c site_i27
  have e_i27 : (i27.val : M31Exact) = (absM31 x.c0.a * absM31 x.c1.a) := by
    rw [v_i27, Nat.cast_mul, e_a, e_c]
  let i28 := U64.wrapping_mul 2#u64 i27
  -- S1 verifier:545: mul no-wrap/no-underflow.
  have site_i28 : 2 * i27.val < 18446744073709551616 := by omega
  have v_i28 : i28.val = 2 * i27.val := by
    exact u64_mul_no_wrap 2#u64 i27 site_i28
  have e_i28 : (i28.val : M31Exact) = (2 * (absM31 x.c0.a * absM31 x.c1.a)) := by
    rw [v_i28, Nat.cast_mul, e_i27]
    rfl
  let i29 := U64.wrapping_mul 2#u64 i5
  -- S1 verifier:546: mul no-wrap/no-underflow.
  have site_i29 : 2 * i5.val < 18446744073709551616 := by omega
  have v_i29 : i29.val = 2 * i5.val := by
    exact u64_mul_no_wrap 2#u64 i5 site_i29
  have e_i29 : (i29.val : M31Exact) = (2 * 0) := by
    rw [v_i29, Nat.cast_mul, e_i5]
    rfl
  let i30 := U64.wrapping_add i28 i29
  -- S1 verifier:547: add no-wrap/no-underflow.
  have site_i30 : i28.val + i29.val < 18446744073709551616 := by omega
  have v_i30 : i30.val = i28.val + i29.val := by
    exact u64_add_no_wrap i28 i29 site_i30
  have e_i30 : (i30.val : M31Exact) = ((2 * (absM31 x.c0.a * absM31 x.c1.a)) + (2 * 0)) := by
    rw [v_i30, Nat.cast_add, e_i28, e_i29]
  let i31 := U64.wrapping_mul b d
  have product_i31 : b.val * d.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:548: mul no-wrap/no-underflow.
  have site_i31 : b.val * d.val < 18446744073709551616 := by omega
  have v_i31 : i31.val = b.val * d.val := by
    exact u64_mul_no_wrap b d site_i31
  have e_i31 : (i31.val : M31Exact) = (absM31 x.c0.b * absM31 x.c1.b) := by
    rw [v_i31, Nat.cast_mul, e_b, e_d]
  let i32 := U64.wrapping_mul 2#u64 i31
  -- S1 verifier:549: mul no-wrap/no-underflow.
  have site_i32 : 2 * i31.val < 18446744073709551616 := by omega
  have v_i32 : i32.val = 2 * i31.val := by
    exact u64_mul_no_wrap 2#u64 i31 site_i32
  have e_i32 : (i32.val : M31Exact) = (2 * (absM31 x.c0.b * absM31 x.c1.b)) := by
    rw [v_i32, Nat.cast_mul, e_i31]
    rfl
  let i33 := U64.wrapping_sub i30 i32
  -- S1 verifier:550: sub no-wrap/no-underflow.
  have site_i33 : i32.val ≤ i30.val := by omega
  have v_i33 : i33.val = i30.val - i32.val := by
    exact u64_sub_no_wrap i30 i32 site_i33
  have e_i33 : (i33.val : M31Exact) = (((2 * (absM31 x.c0.a * absM31 x.c1.a)) + (2 * 0)) - (2 * (absM31 x.c0.b * absM31 x.c1.b))) := by
    rw [v_i33, Nat.cast_sub site_i33, e_i30, e_i32]
  obtain ⟨i34, h_i34, c_i34, e_i34⟩ := reduce_u64_refines i33
  rw [e_i33] at e_i34
  let i35 := U64.wrapping_mul a d
  have product_i35 : a.val * d.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:552: mul no-wrap/no-underflow.
  have site_i35 : a.val * d.val < 18446744073709551616 := by omega
  have v_i35 : i35.val = a.val * d.val := by
    exact u64_mul_no_wrap a d site_i35
  have e_i35 : (i35.val : M31Exact) = (absM31 x.c0.a * absM31 x.c1.b) := by
    rw [v_i35, Nat.cast_mul, e_a, e_d]
  let i36 := U64.wrapping_mul 2#u64 i35
  -- S1 verifier:553: mul no-wrap/no-underflow.
  have site_i36 : 2 * i35.val < 18446744073709551616 := by omega
  have v_i36 : i36.val = 2 * i35.val := by
    exact u64_mul_no_wrap 2#u64 i35 site_i36
  have e_i36 : (i36.val : M31Exact) = (2 * (absM31 x.c0.a * absM31 x.c1.b)) := by
    rw [v_i36, Nat.cast_mul, e_i35]
    rfl
  let i37 := U64.wrapping_mul b c
  have product_i37 : b.val * c.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:554: mul no-wrap/no-underflow.
  have site_i37 : b.val * c.val < 18446744073709551616 := by omega
  have v_i37 : i37.val = b.val * c.val := by
    exact u64_mul_no_wrap b c site_i37
  have e_i37 : (i37.val : M31Exact) = (absM31 x.c0.b * absM31 x.c1.a) := by
    rw [v_i37, Nat.cast_mul, e_b, e_c]
  let i38 := U64.wrapping_mul 2#u64 i37
  -- S1 verifier:555: mul no-wrap/no-underflow.
  have site_i38 : 2 * i37.val < 18446744073709551616 := by omega
  have v_i38 : i38.val = 2 * i37.val := by
    exact u64_mul_no_wrap 2#u64 i37 site_i38
  have e_i38 : (i38.val : M31Exact) = (2 * (absM31 x.c0.b * absM31 x.c1.a)) := by
    rw [v_i38, Nat.cast_mul, e_i37]
    rfl
  let i39 := U64.wrapping_add i36 i38
  -- S1 verifier:556: add no-wrap/no-underflow.
  have site_i39 : i36.val + i38.val < 18446744073709551616 := by omega
  have v_i39 : i39.val = i36.val + i38.val := by
    exact u64_add_no_wrap i36 i38 site_i39
  have e_i39 : (i39.val : M31Exact) = ((2 * (absM31 x.c0.a * absM31 x.c1.b)) + (2 * (absM31 x.c0.b * absM31 x.c1.a))) := by
    rw [v_i39, Nat.cast_add, e_i36, e_i38]
  obtain ⟨i40, h_i40, c_i40, e_i40⟩ := reduce_u64_refines i39
  rw [e_i39] at e_i40
  refine ⟨{ c0 := { a := i20, b := i26 }, c1 := { a := i34, b := i40 } }, ?_, ⟨⟨c_i20, c_i26⟩, ⟨c_i34, c_i40⟩⟩, ?_⟩
  · simp only [aspis_core.field.QM31.square, bind_lift, qm31_square_PP_value, aspis_core.field.QM31.square.closure.Insts.CoreOpsFunctionFnTupleU64U64.call, bind_ok]
    change (do
      let r_i20 ← aspis_core.field.reduce_u64 i19
      let r_i26 ← aspis_core.field.reduce_u64 i25
      let r_i34 ← aspis_core.field.reduce_u64 i33
      let r_i40 ← aspis_core.field.reduce_u64 i39
      Result.ok ({ c0 := { a := r_i20, b := r_i26 }, c1 := { a := r_i34, b := r_i40 } } : aspis_core.field.QM31)) = _
    simp only [h_i20, h_i26, h_i34, h_i40, bind_tc_ok]
  · simp only [absM31] at e_i20 e_i26 e_i34 e_i40
    ext <;> simp [absQM31, absCM31, e_i20, e_i26, e_i34, e_i40, absM31, pow_two] <;> ring

#print axioms qm31_square_PP_value
#print axioms qm31_square_refines
end AspisRefine
