import AspisQM31InverseRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1 AspisV8R15.ExactTowerBase

/-- Source helper factoring only the arithmetic tail of qm31_pack_base4. -/
def pack4Kernel (v0 v1 v2 v3 : aspis_core.field.QM31) : Result aspis_core.field.QM31 := do
  let p ← lift (core.convert.num.FromU64U32.from aspis_core.field.P)
  let i2 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c0.a
  let i3 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c0.b
  let i4 ← lift (Std.U64.wrapping_sub p i3)
  let i5 ← lift (Std.U64.wrapping_add i2 i4)
  let i6 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c1.a
  let i7 ← lift (Std.U64.wrapping_mul 2#u64 i6)
  let i8 ← lift (Std.U64.wrapping_add i5 i7)
  let i9 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c1.b
  let i10 ← lift (Std.U64.wrapping_sub p i9)
  let i11 ← lift (Std.U64.wrapping_add i8 i10)
  let i12 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c1.a
  let i13 ← lift (Std.U64.wrapping_sub p i12)
  let i14 ← lift (Std.U64.wrapping_add i11 i13)
  let i15 ← lift (Std.U64.wrapping_mul 2#u64 p)
  let i16 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c1.b
  let i17 ← lift (Std.U64.wrapping_mul 2#u64 i16)
  let i18 ← lift (Std.U64.wrapping_sub i15 i17)
  let c0_a ← lift (Std.U64.wrapping_add i14 i18)
  let i19 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c0.b
  let i20 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c0.a
  let i21 ← lift (Std.U64.wrapping_add i19 i20)
  let i22 ← lift (Std.U64.wrapping_add i21 i6)
  let i23 ← lift (Std.U64.wrapping_mul 2#u64 i9)
  let i24 ← lift (Std.U64.wrapping_add i22 i23)
  let i25 ← lift (Std.U64.wrapping_mul 2#u64 i12)
  let i26 ← lift (Std.U64.wrapping_add i24 i25)
  let i27 ← lift (Std.U64.wrapping_sub p i16)
  let c0_b ← lift (Std.U64.wrapping_add i26 i27)
  let i28 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c1.a
  let i29 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c1.b
  let i30 ← lift (Std.U64.wrapping_sub p i29)
  let i31 ← lift (Std.U64.wrapping_add i28 i30)
  let i32 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c0.a
  let i33 ← lift (Std.U64.wrapping_add i31 i32)
  let i34 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c0.b
  let i35 ← lift (Std.U64.wrapping_sub p i34)
  let c1_a ← lift (Std.U64.wrapping_add i33 i35)
  let i36 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v0.c1.b
  let i37 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v1.c1.a
  let i38 ← lift (Std.U64.wrapping_add i36 i37)
  let i39 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v2.c0.b
  let i40 ← lift (Std.U64.wrapping_add i38 i39)
  let i41 ← aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call () v3.c0.a
  let c1_b ← lift (Std.U64.wrapping_add i40 i41)
  let m ← aspis_core.field.M31.reduce_u64 c0_a
  let m1 ← aspis_core.field.M31.reduce_u64 c0_b
  let c ← aspis_core.field.CM31.new m m1
  let m2 ← aspis_core.field.M31.reduce_u64 c1_a
  let m3 ← aspis_core.field.M31.reduce_u64 c1_b
  let c1 ← aspis_core.field.CM31.new m2 m3
  Result.ok { c0 := c, c1 }


/-- The fixed four-coordinate packing kernel is v0 + i*v1 + u*v2 + (i*u)*v3.
All wrapping sites in its arithmetic tail are discharged from canonicality. -/
theorem pack4Kernel_refines (v0 v1 v2 v3 : aspis_core.field.QM31)
    (h0 : CanonQM31 v0) (h1 : CanonQM31 v1) (h2 : CanonQM31 v2) (h3 : CanonQM31 v3) :
    ∃ z, pack4Kernel v0 v1 v2 v3 = Result.ok z ∧ CanonQM31 z ∧
      absQM31 z = absQM31 v0 +
        (⟨AspisWideTower.cm31I, 0⟩ : QM31Exact) * absQM31 v1 +
        AspisWideTower.wideU * absQM31 v2 +
        ((⟨AspisWideTower.cm31I, 0⟩ : QM31Exact) * AspisWideTower.wideU) * absQM31 v3 := by
  have canon_0_c0_a : v0.c0.a.val ≤ 2147483646 := by
    have h := h0.1.1
    unfold CanonM31 P at h
    omega
  have canon_0_c0_b : v0.c0.b.val ≤ 2147483646 := by
    have h := h0.1.2
    unfold CanonM31 P at h
    omega
  have canon_0_c1_a : v0.c1.a.val ≤ 2147483646 := by
    have h := h0.2.1
    unfold CanonM31 P at h
    omega
  have canon_0_c1_b : v0.c1.b.val ≤ 2147483646 := by
    have h := h0.2.2
    unfold CanonM31 P at h
    omega
  have canon_1_c0_a : v1.c0.a.val ≤ 2147483646 := by
    have h := h1.1.1
    unfold CanonM31 P at h
    omega
  have canon_1_c0_b : v1.c0.b.val ≤ 2147483646 := by
    have h := h1.1.2
    unfold CanonM31 P at h
    omega
  have canon_1_c1_a : v1.c1.a.val ≤ 2147483646 := by
    have h := h1.2.1
    unfold CanonM31 P at h
    omega
  have canon_1_c1_b : v1.c1.b.val ≤ 2147483646 := by
    have h := h1.2.2
    unfold CanonM31 P at h
    omega
  have canon_2_c0_a : v2.c0.a.val ≤ 2147483646 := by
    have h := h2.1.1
    unfold CanonM31 P at h
    omega
  have canon_2_c0_b : v2.c0.b.val ≤ 2147483646 := by
    have h := h2.1.2
    unfold CanonM31 P at h
    omega
  have canon_2_c1_a : v2.c1.a.val ≤ 2147483646 := by
    have h := h2.2.1
    unfold CanonM31 P at h
    omega
  have canon_2_c1_b : v2.c1.b.val ≤ 2147483646 := by
    have h := h2.2.2
    unfold CanonM31 P at h
    omega
  have canon_3_c0_a : v3.c0.a.val ≤ 2147483646 := by
    have h := h3.1.1
    unfold CanonM31 P at h
    omega
  have canon_3_c0_b : v3.c0.b.val ≤ 2147483646 := by
    have h := h3.1.2
    unfold CanonM31 P at h
    omega
  have canon_3_c1_a : v3.c1.a.val ≤ 2147483646 := by
    have h := h3.2.1
    unfold CanonM31 P at h
    omega
  have canon_3_c1_b : v3.c1.b.val ≤ 2147483646 := by
    have h := h3.2.2
    unfold CanonM31 P at h
    omega
  let p := core.convert.num.FromU64U32.from aspis_core.field.P
  have v_p : p.val = 2147483647 := by
    rw [core.convert.num.FromU64U32.from_val_eq, emitted_P_val]
  have e_p : (p.val : M31Exact) = 0 := by
    rw [v_p]
    exact ZMod.natCast_self P
  let i2 := core.convert.num.FromU64U32.from v0.c0.a
  have v_i2 : i2.val = v0.c0.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v0.c0.a
  have e_i2 : (i2.val : M31Exact) = absM31 v0.c0.a := by
    rw [v_i2]
    rfl
  let i3 := core.convert.num.FromU64U32.from v1.c0.b
  have v_i3 : i3.val = v1.c0.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v1.c0.b
  have e_i3 : (i3.val : M31Exact) = absM31 v1.c0.b := by
    rw [v_i3]
    rfl
  let i4 := U64.wrapping_sub p i3
  -- S1 verifier:2239.
  have site_i4 : i3.val ≤ p.val := by omega
  have v_i4 : i4.val = p.val - i3.val := u64_sub_no_wrap p i3 site_i4
  have e_i4 : (i4.val : M31Exact) = (0 - absM31 v1.c0.b) := by
    rw [v_i4, Nat.cast_sub site_i4, e_p, e_i3]
  let i5 := U64.wrapping_add i2 i4
  -- S1 verifier:2240.
  have site_i5 : i2.val + i4.val < 18446744073709551616 := by omega
  have v_i5 : i5.val = i2.val + i4.val := u64_add_no_wrap i2 i4 site_i5
  have e_i5 : (i5.val : M31Exact) = (absM31 v0.c0.a + (0 - absM31 v1.c0.b)) := by
    rw [v_i5, Nat.cast_add, e_i2, e_i4]
  let i6 := core.convert.num.FromU64U32.from v2.c1.a
  have v_i6 : i6.val = v2.c1.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v2.c1.a
  have e_i6 : (i6.val : M31Exact) = absM31 v2.c1.a := by
    rw [v_i6]
    rfl
  let i7 := U64.wrapping_mul 2#u64 i6
  -- S1 verifier:2244.
  have site_i7 : 2 * i6.val < 18446744073709551616 := by omega
  have v_i7 : i7.val = 2 * i6.val := u64_mul_no_wrap 2#u64 i6 site_i7
  have e_i7 : (i7.val : M31Exact) = (2 * absM31 v2.c1.a) := by
    rw [v_i7, Nat.cast_mul, e_i6]
    rfl
  let i8 := U64.wrapping_add i5 i7
  -- S1 verifier:2245.
  have site_i8 : i5.val + i7.val < 18446744073709551616 := by omega
  have v_i8 : i8.val = i5.val + i7.val := u64_add_no_wrap i5 i7 site_i8
  have e_i8 : (i8.val : M31Exact) = ((absM31 v0.c0.a + (0 - absM31 v1.c0.b)) + (2 * absM31 v2.c1.a)) := by
    rw [v_i8, Nat.cast_add, e_i5, e_i7]
  let i9 := core.convert.num.FromU64U32.from v2.c1.b
  have v_i9 : i9.val = v2.c1.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v2.c1.b
  have e_i9 : (i9.val : M31Exact) = absM31 v2.c1.b := by
    rw [v_i9]
    rfl
  let i10 := U64.wrapping_sub p i9
  -- S1 verifier:2249.
  have site_i10 : i9.val ≤ p.val := by omega
  have v_i10 : i10.val = p.val - i9.val := u64_sub_no_wrap p i9 site_i10
  have e_i10 : (i10.val : M31Exact) = (0 - absM31 v2.c1.b) := by
    rw [v_i10, Nat.cast_sub site_i10, e_p, e_i9]
  let i11 := U64.wrapping_add i8 i10
  -- S1 verifier:2250.
  have site_i11 : i8.val + i10.val < 18446744073709551616 := by omega
  have v_i11 : i11.val = i8.val + i10.val := u64_add_no_wrap i8 i10 site_i11
  have e_i11 : (i11.val : M31Exact) = (((absM31 v0.c0.a + (0 - absM31 v1.c0.b)) + (2 * absM31 v2.c1.a)) + (0 - absM31 v2.c1.b)) := by
    rw [v_i11, Nat.cast_add, e_i8, e_i10]
  let i12 := core.convert.num.FromU64U32.from v3.c1.a
  have v_i12 : i12.val = v3.c1.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v3.c1.a
  have e_i12 : (i12.val : M31Exact) = absM31 v3.c1.a := by
    rw [v_i12]
    rfl
  let i13 := U64.wrapping_sub p i12
  -- S1 verifier:2254.
  have site_i13 : i12.val ≤ p.val := by omega
  have v_i13 : i13.val = p.val - i12.val := u64_sub_no_wrap p i12 site_i13
  have e_i13 : (i13.val : M31Exact) = (0 - absM31 v3.c1.a) := by
    rw [v_i13, Nat.cast_sub site_i13, e_p, e_i12]
  let i14 := U64.wrapping_add i11 i13
  -- S1 verifier:2255.
  have site_i14 : i11.val + i13.val < 18446744073709551616 := by omega
  have v_i14 : i14.val = i11.val + i13.val := u64_add_no_wrap i11 i13 site_i14
  have e_i14 : (i14.val : M31Exact) = ((((absM31 v0.c0.a + (0 - absM31 v1.c0.b)) + (2 * absM31 v2.c1.a)) + (0 - absM31 v2.c1.b)) + (0 - absM31 v3.c1.a)) := by
    rw [v_i14, Nat.cast_add, e_i11, e_i13]
  let i15 := U64.wrapping_mul 2#u64 p
  -- S1 verifier:2256.
  have site_i15 : 2 * p.val < 18446744073709551616 := by omega
  have v_i15 : i15.val = 2 * p.val := u64_mul_no_wrap 2#u64 p site_i15
  have e_i15 : (i15.val : M31Exact) = (2 * 0) := by
    rw [v_i15, Nat.cast_mul, e_p]
    rfl
  let i16 := core.convert.num.FromU64U32.from v3.c1.b
  have v_i16 : i16.val = v3.c1.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v3.c1.b
  have e_i16 : (i16.val : M31Exact) = absM31 v3.c1.b := by
    rw [v_i16]
    rfl
  let i17 := U64.wrapping_mul 2#u64 i16
  -- S1 verifier:2260.
  have site_i17 : 2 * i16.val < 18446744073709551616 := by omega
  have v_i17 : i17.val = 2 * i16.val := u64_mul_no_wrap 2#u64 i16 site_i17
  have e_i17 : (i17.val : M31Exact) = (2 * absM31 v3.c1.b) := by
    rw [v_i17, Nat.cast_mul, e_i16]
    rfl
  let i18 := U64.wrapping_sub i15 i17
  -- S1 verifier:2261.
  have site_i18 : i17.val ≤ i15.val := by omega
  have v_i18 : i18.val = i15.val - i17.val := u64_sub_no_wrap i15 i17 site_i18
  have e_i18 : (i18.val : M31Exact) = ((2 * 0) - (2 * absM31 v3.c1.b)) := by
    rw [v_i18, Nat.cast_sub site_i18, e_i15, e_i17]
  let c0_a := U64.wrapping_add i14 i18
  -- S1 verifier:2262.
  have site_c0_a : i14.val + i18.val < 18446744073709551616 := by omega
  have v_c0_a : c0_a.val = i14.val + i18.val := u64_add_no_wrap i14 i18 site_c0_a
  have e_c0_a : (c0_a.val : M31Exact) = (((((absM31 v0.c0.a + (0 - absM31 v1.c0.b)) + (2 * absM31 v2.c1.a)) + (0 - absM31 v2.c1.b)) + (0 - absM31 v3.c1.a)) + ((2 * 0) - (2 * absM31 v3.c1.b))) := by
    rw [v_c0_a, Nat.cast_add, e_i14, e_i18]
  let i19 := core.convert.num.FromU64U32.from v0.c0.b
  have v_i19 : i19.val = v0.c0.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v0.c0.b
  have e_i19 : (i19.val : M31Exact) = absM31 v0.c0.b := by
    rw [v_i19]
    rfl
  let i20 := core.convert.num.FromU64U32.from v1.c0.a
  have v_i20 : i20.val = v1.c0.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v1.c0.a
  have e_i20 : (i20.val : M31Exact) = absM31 v1.c0.a := by
    rw [v_i20]
    rfl
  let i21 := U64.wrapping_add i19 i20
  -- S1 verifier:2269.
  have site_i21 : i19.val + i20.val < 18446744073709551616 := by omega
  have v_i21 : i21.val = i19.val + i20.val := u64_add_no_wrap i19 i20 site_i21
  have e_i21 : (i21.val : M31Exact) = (absM31 v0.c0.b + absM31 v1.c0.a) := by
    rw [v_i21, Nat.cast_add, e_i19, e_i20]
  let i22 := U64.wrapping_add i21 i6
  -- S1 verifier:2270.
  have site_i22 : i21.val + i6.val < 18446744073709551616 := by omega
  have v_i22 : i22.val = i21.val + i6.val := u64_add_no_wrap i21 i6 site_i22
  have e_i22 : (i22.val : M31Exact) = ((absM31 v0.c0.b + absM31 v1.c0.a) + absM31 v2.c1.a) := by
    rw [v_i22, Nat.cast_add, e_i21, e_i6]
  let i23 := U64.wrapping_mul 2#u64 i9
  -- S1 verifier:2271.
  have site_i23 : 2 * i9.val < 18446744073709551616 := by omega
  have v_i23 : i23.val = 2 * i9.val := u64_mul_no_wrap 2#u64 i9 site_i23
  have e_i23 : (i23.val : M31Exact) = (2 * absM31 v2.c1.b) := by
    rw [v_i23, Nat.cast_mul, e_i9]
    rfl
  let i24 := U64.wrapping_add i22 i23
  -- S1 verifier:2272.
  have site_i24 : i22.val + i23.val < 18446744073709551616 := by omega
  have v_i24 : i24.val = i22.val + i23.val := u64_add_no_wrap i22 i23 site_i24
  have e_i24 : (i24.val : M31Exact) = (((absM31 v0.c0.b + absM31 v1.c0.a) + absM31 v2.c1.a) + (2 * absM31 v2.c1.b)) := by
    rw [v_i24, Nat.cast_add, e_i22, e_i23]
  let i25 := U64.wrapping_mul 2#u64 i12
  -- S1 verifier:2273.
  have site_i25 : 2 * i12.val < 18446744073709551616 := by omega
  have v_i25 : i25.val = 2 * i12.val := u64_mul_no_wrap 2#u64 i12 site_i25
  have e_i25 : (i25.val : M31Exact) = (2 * absM31 v3.c1.a) := by
    rw [v_i25, Nat.cast_mul, e_i12]
    rfl
  let i26 := U64.wrapping_add i24 i25
  -- S1 verifier:2274.
  have site_i26 : i24.val + i25.val < 18446744073709551616 := by omega
  have v_i26 : i26.val = i24.val + i25.val := u64_add_no_wrap i24 i25 site_i26
  have e_i26 : (i26.val : M31Exact) = ((((absM31 v0.c0.b + absM31 v1.c0.a) + absM31 v2.c1.a) + (2 * absM31 v2.c1.b)) + (2 * absM31 v3.c1.a)) := by
    rw [v_i26, Nat.cast_add, e_i24, e_i25]
  let i27 := U64.wrapping_sub p i16
  -- S1 verifier:2275.
  have site_i27 : i16.val ≤ p.val := by omega
  have v_i27 : i27.val = p.val - i16.val := u64_sub_no_wrap p i16 site_i27
  have e_i27 : (i27.val : M31Exact) = (0 - absM31 v3.c1.b) := by
    rw [v_i27, Nat.cast_sub site_i27, e_p, e_i16]
  let c0_b := U64.wrapping_add i26 i27
  -- S1 verifier:2276.
  have site_c0_b : i26.val + i27.val < 18446744073709551616 := by omega
  have v_c0_b : c0_b.val = i26.val + i27.val := u64_add_no_wrap i26 i27 site_c0_b
  have e_c0_b : (c0_b.val : M31Exact) = (((((absM31 v0.c0.b + absM31 v1.c0.a) + absM31 v2.c1.a) + (2 * absM31 v2.c1.b)) + (2 * absM31 v3.c1.a)) + (0 - absM31 v3.c1.b)) := by
    rw [v_c0_b, Nat.cast_add, e_i26, e_i27]
  let i28 := core.convert.num.FromU64U32.from v0.c1.a
  have v_i28 : i28.val = v0.c1.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v0.c1.a
  have e_i28 : (i28.val : M31Exact) = absM31 v0.c1.a := by
    rw [v_i28]
    rfl
  let i29 := core.convert.num.FromU64U32.from v1.c1.b
  have v_i29 : i29.val = v1.c1.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v1.c1.b
  have e_i29 : (i29.val : M31Exact) = absM31 v1.c1.b := by
    rw [v_i29]
    rfl
  let i30 := U64.wrapping_sub p i29
  -- S1 verifier:2283.
  have site_i30 : i29.val ≤ p.val := by omega
  have v_i30 : i30.val = p.val - i29.val := u64_sub_no_wrap p i29 site_i30
  have e_i30 : (i30.val : M31Exact) = (0 - absM31 v1.c1.b) := by
    rw [v_i30, Nat.cast_sub site_i30, e_p, e_i29]
  let i31 := U64.wrapping_add i28 i30
  -- S1 verifier:2284.
  have site_i31 : i28.val + i30.val < 18446744073709551616 := by omega
  have v_i31 : i31.val = i28.val + i30.val := u64_add_no_wrap i28 i30 site_i31
  have e_i31 : (i31.val : M31Exact) = (absM31 v0.c1.a + (0 - absM31 v1.c1.b)) := by
    rw [v_i31, Nat.cast_add, e_i28, e_i30]
  let i32 := core.convert.num.FromU64U32.from v2.c0.a
  have v_i32 : i32.val = v2.c0.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v2.c0.a
  have e_i32 : (i32.val : M31Exact) = absM31 v2.c0.a := by
    rw [v_i32]
    rfl
  let i33 := U64.wrapping_add i31 i32
  -- S1 verifier:2288.
  have site_i33 : i31.val + i32.val < 18446744073709551616 := by omega
  have v_i33 : i33.val = i31.val + i32.val := u64_add_no_wrap i31 i32 site_i33
  have e_i33 : (i33.val : M31Exact) = ((absM31 v0.c1.a + (0 - absM31 v1.c1.b)) + absM31 v2.c0.a) := by
    rw [v_i33, Nat.cast_add, e_i31, e_i32]
  let i34 := core.convert.num.FromU64U32.from v3.c0.b
  have v_i34 : i34.val = v3.c0.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v3.c0.b
  have e_i34 : (i34.val : M31Exact) = absM31 v3.c0.b := by
    rw [v_i34]
    rfl
  let i35 := U64.wrapping_sub p i34
  -- S1 verifier:2292.
  have site_i35 : i34.val ≤ p.val := by omega
  have v_i35 : i35.val = p.val - i34.val := u64_sub_no_wrap p i34 site_i35
  have e_i35 : (i35.val : M31Exact) = (0 - absM31 v3.c0.b) := by
    rw [v_i35, Nat.cast_sub site_i35, e_p, e_i34]
  let c1_a := U64.wrapping_add i33 i35
  -- S1 verifier:2293.
  have site_c1_a : i33.val + i35.val < 18446744073709551616 := by omega
  have v_c1_a : c1_a.val = i33.val + i35.val := u64_add_no_wrap i33 i35 site_c1_a
  have e_c1_a : (c1_a.val : M31Exact) = (((absM31 v0.c1.a + (0 - absM31 v1.c1.b)) + absM31 v2.c0.a) + (0 - absM31 v3.c0.b)) := by
    rw [v_c1_a, Nat.cast_add, e_i33, e_i35]
  let i36 := core.convert.num.FromU64U32.from v0.c1.b
  have v_i36 : i36.val = v0.c1.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v0.c1.b
  have e_i36 : (i36.val : M31Exact) = absM31 v0.c1.b := by
    rw [v_i36]
    rfl
  let i37 := core.convert.num.FromU64U32.from v1.c1.a
  have v_i37 : i37.val = v1.c1.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v1.c1.a
  have e_i37 : (i37.val : M31Exact) = absM31 v1.c1.a := by
    rw [v_i37]
    rfl
  let i38 := U64.wrapping_add i36 i37
  -- S1 verifier:2300.
  have site_i38 : i36.val + i37.val < 18446744073709551616 := by omega
  have v_i38 : i38.val = i36.val + i37.val := u64_add_no_wrap i36 i37 site_i38
  have e_i38 : (i38.val : M31Exact) = (absM31 v0.c1.b + absM31 v1.c1.a) := by
    rw [v_i38, Nat.cast_add, e_i36, e_i37]
  let i39 := core.convert.num.FromU64U32.from v2.c0.b
  have v_i39 : i39.val = v2.c0.b.val := by
    exact core.convert.num.FromU64U32.from_val_eq v2.c0.b
  have e_i39 : (i39.val : M31Exact) = absM31 v2.c0.b := by
    rw [v_i39]
    rfl
  let i40 := U64.wrapping_add i38 i39
  -- S1 verifier:2304.
  have site_i40 : i38.val + i39.val < 18446744073709551616 := by omega
  have v_i40 : i40.val = i38.val + i39.val := u64_add_no_wrap i38 i39 site_i40
  have e_i40 : (i40.val : M31Exact) = ((absM31 v0.c1.b + absM31 v1.c1.a) + absM31 v2.c0.b) := by
    rw [v_i40, Nat.cast_add, e_i38, e_i39]
  let i41 := core.convert.num.FromU64U32.from v3.c0.a
  have v_i41 : i41.val = v3.c0.a.val := by
    exact core.convert.num.FromU64U32.from_val_eq v3.c0.a
  have e_i41 : (i41.val : M31Exact) = absM31 v3.c0.a := by
    rw [v_i41]
    rfl
  let c1_b := U64.wrapping_add i40 i41
  -- S1 verifier:2308.
  have site_c1_b : i40.val + i41.val < 18446744073709551616 := by omega
  have v_c1_b : c1_b.val = i40.val + i41.val := u64_add_no_wrap i40 i41 site_c1_b
  have e_c1_b : (c1_b.val : M31Exact) = (((absM31 v0.c1.b + absM31 v1.c1.a) + absM31 v2.c0.b) + absM31 v3.c0.a) := by
    rw [v_c1_b, Nat.cast_add, e_i40, e_i41]
  obtain ⟨m, h_m, c_m, e_m⟩ := m31_reduce_u64_refines c0_a
  rw [e_c0_a] at e_m
  obtain ⟨m1, h_m1, c_m1, e_m1⟩ := m31_reduce_u64_refines c0_b
  rw [e_c0_b] at e_m1
  let c : aspis_core.field.CM31 := ⟨m,m1⟩
  obtain ⟨m2, h_m2, c_m2, e_m2⟩ := m31_reduce_u64_refines c1_a
  rw [e_c1_a] at e_m2
  obtain ⟨m3, h_m3, c_m3, e_m3⟩ := m31_reduce_u64_refines c1_b
  rw [e_c1_b] at e_m3
  let c1 : aspis_core.field.CM31 := ⟨m2,m3⟩
  refine ⟨{ c0 := c, c1 }, ?_, ⟨⟨c_m,c_m1⟩,⟨c_m2,c_m3⟩⟩, ?_⟩
  · simp only [aspis_core.field.CM31.new, pack4Kernel, aspis_core.field.qm31_pack_base4.closure.Insts.CoreOpsFunctionFnTupleM31U64.call, bind_lift, bind_ok]
    change (do
      let r_m ← aspis_core.field.M31.reduce_u64 c0_a
      let r_m1 ← aspis_core.field.M31.reduce_u64 c0_b
      let r_m2 ← aspis_core.field.M31.reduce_u64 c1_a
      let r_m3 ← aspis_core.field.M31.reduce_u64 c1_b
      Result.ok ({c0 := {a := r_m,b := r_m1}, c1 := {a := r_m2,b := r_m3}} : aspis_core.field.QM31)) = _
    simp only [h_m,h_m1,h_m2,h_m3,aspis_core.field.CM31.new, bind_tc_ok, bind_ok, c, c1]
  · simp only [absM31] at e_m e_m1 e_m2 e_m3
    ext <;> simp only [absQM31,absCM31, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im] <;>
      simp [absM31,c,c1,e_m,e_m1,e_m2,e_m3,AspisWideTower.cm31I,AspisWideTower.wideU,qm31R] <;> simp only [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one, mul_one, zero_mul, mul_zero, add_zero, zero_add, sub_zero] <;> ring
#print axioms pack4Kernel_refines
end AspisRefine
