import AspisQM31MulRefine

set_option maxRecDepth 4096

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

abbrev qLimbs (x : aspis_core.field.QM31) : aspis_r1_cost_probe.fast_pairing.canonical.Q :=
  Array.make 4#usize [x.c0.a, x.c0.b, x.c1.a, x.c1.b]

def absRaw (a b c d : U64) : QM31Exact :=
  ⟨⟨(a.val : M31Exact), (b.val : M31Exact)⟩,
   ⟨(c.val : M31Exact), (d.val : M31Exact)⟩⟩

theorem pairing_P_eq : aspis_r1_cost_probe.fast_pairing.canonical.P = aspis_core.field.P := by
  unfold aspis_r1_cost_probe.fast_pairing.canonical.P aspis_core.field.P
  rfl

theorem pairing_raw_PP_value :
    aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.PP = Result.ok (4611686014132420609#u64) := by
  unfold aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.PP
  rw [pairing_P_eq]
  simpa only [aspis_core.field.QM31.mul.PP] using qm31_mul_PP_value

@[simp] theorem array_four_0 {α : Type} (a b c d : α) :
    Array.index_usize (Array.make 4#usize [a,b,c,d]) 0#usize = Result.ok a := by
  simp [Array.index_usize]
@[simp] theorem array_four_1 {α : Type} (a b c d : α) :
    Array.index_usize (Array.make 4#usize [a,b,c,d]) 1#usize = Result.ok b := by
  simp [Array.index_usize]
@[simp] theorem array_four_2 {α : Type} (a b c d : α) :
    Array.index_usize (Array.make 4#usize [a,b,c,d]) 2#usize = Result.ok c := by
  simp [Array.index_usize]
@[simp] theorem array_four_3 {α : Type} (a b c d : α) :
    Array.index_usize (Array.make 4#usize [a,b,c,d]) 3#usize = Result.ok d := by
  simp [Array.index_usize]

/-- Raw representatives need not be canonical: their four residues are the
unchanged model QM31 product. Every S1 arithmetic site is discharged below
using the corrected 3P bounds, never the superseded 2^63 claim. -/
theorem pairing_raw_refines (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ a b c d : U64,
      aspis_r1_cost_probe.fast_pairing.canonical.Q.raw (qLimbs x) (qLimbs y) =
        Result.ok (Array.make 4#usize [a,b,c,d]) ∧
      absRaw a b c d = absQM31 x * absQM31 y := by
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
  -- S1 verifier:5396: mul no-wrap/no-underflow.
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
  -- S1 verifier:5398: add no-wrap/no-underflow.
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
  -- S1 verifier:5399: mul no-wrap/no-underflow.
  have site_i11 : d.val * h.val < 18446744073709551616 := by omega
  have v_i11 : i11.val = d.val * h.val := by
    exact u64_mul_no_wrap d h site_i11
  have e_i11 : (i11.val : M31Exact) = (absM31 x.c1.b * absM31 y.c1.b) := by
    rw [v_i11, Nat.cast_mul, e_d, e_h]
  let i12 := U64.wrapping_sub i10 i11
  -- S1 verifier:5400: sub no-wrap/no-underflow.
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
  -- S1 verifier:5404: mul no-wrap/no-underflow.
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
  -- S1 verifier:5405: mul no-wrap/no-underflow.
  have site_i14 : d.val * g.val < 18446744073709551616 := by omega
  have v_i14 : i14.val = d.val * g.val := by
    exact u64_mul_no_wrap d g site_i14
  have e_i14 : (i14.val : M31Exact) = (absM31 x.c1.b * absM31 y.c1.a) := by
    rw [v_i14, Nat.cast_mul, e_d, e_g]
  let i15 := U64.wrapping_add i13 i14
  -- S1 verifier:5406: add no-wrap/no-underflow.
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
  -- S1 verifier:5410: mul no-wrap/no-underflow.
  have site_i16 : a.val * e.val < 18446744073709551616 := by omega
  have v_i16 : i16.val = a.val * e.val := by
    exact u64_mul_no_wrap a e site_i16
  have e_i16 : (i16.val : M31Exact) = (absM31 x.c0.a * absM31 y.c0.a) := by
    rw [v_i16, Nat.cast_mul, e_a, e_e]
  let i17 := U64.wrapping_add i16 i9
  -- S1 verifier:5411: add no-wrap/no-underflow.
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
  -- S1 verifier:5412: mul no-wrap/no-underflow.
  have site_i18 : b.val * f.val < 18446744073709551616 := by omega
  have v_i18 : i18.val = b.val * f.val := by
    exact u64_mul_no_wrap b f site_i18
  have e_i18 : (i18.val : M31Exact) = (absM31 x.c0.b * absM31 y.c0.b) := by
    rw [v_i18, Nat.cast_mul, e_b, e_f]
  let i19 := U64.wrapping_sub i17 i18
  -- S1 verifier:5413: sub no-wrap/no-underflow.
  have site_i19 : i18.val ≤ i17.val := by omega
  have v_i19 : i19.val = i17.val - i18.val := by
    exact u64_sub_no_wrap i17 i18 site_i19
  have e_i19 : (i19.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) := by
    rw [v_i19, Nat.cast_sub site_i19, e_i17, e_i18]
  let i20 := U64.wrapping_mul 2#u64 u
  -- S1 verifier:5414: mul no-wrap/no-underflow.
  have site_i20 : 2 * u.val < 18446744073709551616 := by omega
  have v_i20 : i20.val = 2 * u.val := by
    exact u64_mul_no_wrap 2#u64 u site_i20
  have e_i20 : (i20.val : M31Exact) = (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) := by
    rw [v_i20, Nat.cast_mul, e_u]
    rfl
  let i21 := U64.wrapping_add i19 i20
  -- S1 verifier:5415: add no-wrap/no-underflow.
  have site_i21 : i19.val + i20.val < 18446744073709551616 := by omega
  have v_i21 : i21.val = i19.val + i20.val := by
    exact u64_add_no_wrap i19 i20 site_i21
  have e_i21 : (i21.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) := by
    rw [v_i21, Nat.cast_add, e_i19, e_i20]
  let i22 := U64.wrapping_mul 3#u64 p
  -- S1 verifier:5419: mul no-wrap/no-underflow.
  have site_i22 : 3 * p.val < 18446744073709551616 := by omega
  have v_i22 : i22.val = 3 * p.val := by
    exact u64_mul_no_wrap 3#u64 p site_i22
  have e_i22 : (i22.val : M31Exact) = (3 * 0) := by
    rw [v_i22, Nat.cast_mul, e_p]
    rfl
  let i23 := U64.wrapping_add i21 i22
  -- S1 verifier:5420: add no-wrap/no-underflow.
  have site_i23 : i21.val + i22.val < 18446744073709551616 := by omega
  have v_i23 : i23.val = i21.val + i22.val := by
    exact u64_add_no_wrap i21 i22 site_i23
  have e_i23 : (i23.val : M31Exact) = (((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) + (3 * 0)) := by
    rw [v_i23, Nat.cast_add, e_i21, e_i22]
  let i24 := U64.wrapping_sub i23 v
  -- S1 verifier:5421: sub no-wrap/no-underflow.
  have site_i24 : v.val ≤ i23.val := by omega
  have v_i24 : i24.val = i23.val - v.val := by
    exact u64_sub_no_wrap i23 v site_i24
  have e_i24 : (i24.val : M31Exact) = ((((((absM31 x.c0.a * absM31 y.c0.a) + 0) - (absM31 x.c0.b * absM31 y.c0.b)) + (2 * (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b)))) + (3 * 0)) - ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a))) := by
    rw [v_i24, Nat.cast_sub site_i24, e_i23, e_v]
  let i26 := U64.wrapping_mul a f
  have product_i26 : a.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5422: mul no-wrap/no-underflow.
  have site_i26 : a.val * f.val < 18446744073709551616 := by omega
  have v_i26 : i26.val = a.val * f.val := by
    exact u64_mul_no_wrap a f site_i26
  have e_i26 : (i26.val : M31Exact) = (absM31 x.c0.a * absM31 y.c0.b) := by
    rw [v_i26, Nat.cast_mul, e_a, e_f]
  let i27 := U64.wrapping_mul b e
  have product_i27 : b.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5423: mul no-wrap/no-underflow.
  have site_i27 : b.val * e.val < 18446744073709551616 := by omega
  have v_i27 : i27.val = b.val * e.val := by
    exact u64_mul_no_wrap b e site_i27
  have e_i27 : (i27.val : M31Exact) = (absM31 x.c0.b * absM31 y.c0.a) := by
    rw [v_i27, Nat.cast_mul, e_b, e_e]
  let i28 := U64.wrapping_add i26 i27
  -- S1 verifier:5424: add no-wrap/no-underflow.
  have site_i28 : i26.val + i27.val < 18446744073709551616 := by omega
  have v_i28 : i28.val = i26.val + i27.val := by
    exact u64_add_no_wrap i26 i27 site_i28
  have e_i28 : (i28.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) := by
    rw [v_i28, Nat.cast_add, e_i26, e_i27]
  let i29 := U64.wrapping_add i28 u
  -- S1 verifier:5425: add no-wrap/no-underflow.
  have site_i29 : i28.val + u.val < 18446744073709551616 := by omega
  have v_i29 : i29.val = i28.val + u.val := by
    exact u64_add_no_wrap i28 u site_i29
  have e_i29 : (i29.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) + (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) := by
    rw [v_i29, Nat.cast_add, e_i28, e_u]
  let i30 := U64.wrapping_mul 2#u64 v
  -- S1 verifier:5426: mul no-wrap/no-underflow.
  have site_i30 : 2 * v.val < 18446744073709551616 := by omega
  have v_i30 : i30.val = 2 * v.val := by
    exact u64_mul_no_wrap 2#u64 v site_i30
  have e_i30 : (i30.val : M31Exact) = (2 * ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a))) := by
    rw [v_i30, Nat.cast_mul, e_v]
    rfl
  let i31 := U64.wrapping_add i29 i30
  -- S1 verifier:5427: add no-wrap/no-underflow.
  have site_i31 : i29.val + i30.val < 18446744073709551616 := by omega
  have v_i31 : i31.val = i29.val + i30.val := by
    exact u64_add_no_wrap i29 i30 site_i31
  have e_i31 : (i31.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c0.b) + (absM31 x.c0.b * absM31 y.c0.a)) + (((absM31 x.c1.a * absM31 y.c1.a) + 0) - (absM31 x.c1.b * absM31 y.c1.b))) + (2 * ((absM31 x.c1.a * absM31 y.c1.b) + (absM31 x.c1.b * absM31 y.c1.a)))) := by
    rw [v_i31, Nat.cast_add, e_i29, e_i30]
  let i33 := U64.wrapping_mul a g
  have product_i33 : a.val * g.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5428: mul no-wrap/no-underflow.
  have site_i33 : a.val * g.val < 18446744073709551616 := by omega
  have v_i33 : i33.val = a.val * g.val := by
    exact u64_mul_no_wrap a g site_i33
  have e_i33 : (i33.val : M31Exact) = (absM31 x.c0.a * absM31 y.c1.a) := by
    rw [v_i33, Nat.cast_mul, e_a, e_g]
  let i34 := U64.wrapping_mul c e
  have product_i34 : c.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5429: mul no-wrap/no-underflow.
  have site_i34 : c.val * e.val < 18446744073709551616 := by omega
  have v_i34 : i34.val = c.val * e.val := by
    exact u64_mul_no_wrap c e site_i34
  have e_i34 : (i34.val : M31Exact) = (absM31 x.c1.a * absM31 y.c0.a) := by
    rw [v_i34, Nat.cast_mul, e_c, e_e]
  let i35 := U64.wrapping_add i33 i34
  -- S1 verifier:5430: add no-wrap/no-underflow.
  have site_i35 : i33.val + i34.val < 18446744073709551616 := by omega
  have v_i35 : i35.val = i33.val + i34.val := by
    exact u64_add_no_wrap i33 i34 site_i35
  have e_i35 : (i35.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) := by
    rw [v_i35, Nat.cast_add, e_i33, e_i34]
  let i36 := U64.wrapping_mul 2#u64 i9
  -- S1 verifier:5431: mul no-wrap/no-underflow.
  have site_i36 : 2 * i9.val < 18446744073709551616 := by omega
  have v_i36 : i36.val = 2 * i9.val := by
    exact u64_mul_no_wrap 2#u64 i9 site_i36
  have e_i36 : (i36.val : M31Exact) = (2 * 0) := by
    rw [v_i36, Nat.cast_mul, e_i9]
    rfl
  let i37 := U64.wrapping_add i35 i36
  -- S1 verifier:5432: add no-wrap/no-underflow.
  have site_i37 : i35.val + i36.val < 18446744073709551616 := by omega
  have v_i37 : i37.val = i35.val + i36.val := by
    exact u64_add_no_wrap i35 i36 site_i37
  have e_i37 : (i37.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) := by
    rw [v_i37, Nat.cast_add, e_i35, e_i36]
  let i38 := U64.wrapping_mul b h
  have product_i38 : b.val * h.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5433: mul no-wrap/no-underflow.
  have site_i38 : b.val * h.val < 18446744073709551616 := by omega
  have v_i38 : i38.val = b.val * h.val := by
    exact u64_mul_no_wrap b h site_i38
  have e_i38 : (i38.val : M31Exact) = (absM31 x.c0.b * absM31 y.c1.b) := by
    rw [v_i38, Nat.cast_mul, e_b, e_h]
  let i39 := U64.wrapping_sub i37 i38
  -- S1 verifier:5434: sub no-wrap/no-underflow.
  have site_i39 : i38.val ≤ i37.val := by omega
  have v_i39 : i39.val = i37.val - i38.val := by
    exact u64_sub_no_wrap i37 i38 site_i39
  have e_i39 : (i39.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) - (absM31 x.c0.b * absM31 y.c1.b)) := by
    rw [v_i39, Nat.cast_sub site_i39, e_i37, e_i38]
  let i40 := U64.wrapping_mul d f
  have product_i40 : d.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5435: mul no-wrap/no-underflow.
  have site_i40 : d.val * f.val < 18446744073709551616 := by omega
  have v_i40 : i40.val = d.val * f.val := by
    exact u64_mul_no_wrap d f site_i40
  have e_i40 : (i40.val : M31Exact) = (absM31 x.c1.b * absM31 y.c0.b) := by
    rw [v_i40, Nat.cast_mul, e_d, e_f]
  let i41 := U64.wrapping_sub i39 i40
  -- S1 verifier:5436: sub no-wrap/no-underflow.
  have site_i41 : i40.val ≤ i39.val := by omega
  have v_i41 : i41.val = i39.val - i40.val := by
    exact u64_sub_no_wrap i39 i40 site_i41
  have e_i41 : (i41.val : M31Exact) = (((((absM31 x.c0.a * absM31 y.c1.a) + (absM31 x.c1.a * absM31 y.c0.a)) + (2 * 0)) - (absM31 x.c0.b * absM31 y.c1.b)) - (absM31 x.c1.b * absM31 y.c0.b)) := by
    rw [v_i41, Nat.cast_sub site_i41, e_i39, e_i40]
  let i43 := U64.wrapping_mul a h
  have product_i43 : a.val * h.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5437: mul no-wrap/no-underflow.
  have site_i43 : a.val * h.val < 18446744073709551616 := by omega
  have v_i43 : i43.val = a.val * h.val := by
    exact u64_mul_no_wrap a h site_i43
  have e_i43 : (i43.val : M31Exact) = (absM31 x.c0.a * absM31 y.c1.b) := by
    rw [v_i43, Nat.cast_mul, e_a, e_h]
  let i44 := U64.wrapping_mul b g
  have product_i44 : b.val * g.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5438: mul no-wrap/no-underflow.
  have site_i44 : b.val * g.val < 18446744073709551616 := by omega
  have v_i44 : i44.val = b.val * g.val := by
    exact u64_mul_no_wrap b g site_i44
  have e_i44 : (i44.val : M31Exact) = (absM31 x.c0.b * absM31 y.c1.a) := by
    rw [v_i44, Nat.cast_mul, e_b, e_g]
  let i45 := U64.wrapping_add i43 i44
  -- S1 verifier:5439: add no-wrap/no-underflow.
  have site_i45 : i43.val + i44.val < 18446744073709551616 := by omega
  have v_i45 : i45.val = i43.val + i44.val := by
    exact u64_add_no_wrap i43 i44 site_i45
  have e_i45 : (i45.val : M31Exact) = ((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) := by
    rw [v_i45, Nat.cast_add, e_i43, e_i44]
  let i46 := U64.wrapping_mul c f
  have product_i46 : c.val * f.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5440: mul no-wrap/no-underflow.
  have site_i46 : c.val * f.val < 18446744073709551616 := by omega
  have v_i46 : i46.val = c.val * f.val := by
    exact u64_mul_no_wrap c f site_i46
  have e_i46 : (i46.val : M31Exact) = (absM31 x.c1.a * absM31 y.c0.b) := by
    rw [v_i46, Nat.cast_mul, e_c, e_f]
  let i47 := U64.wrapping_add i45 i46
  -- S1 verifier:5441: add no-wrap/no-underflow.
  have site_i47 : i45.val + i46.val < 18446744073709551616 := by omega
  have v_i47 : i47.val = i45.val + i46.val := by
    exact u64_add_no_wrap i45 i46 site_i47
  have e_i47 : (i47.val : M31Exact) = (((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) + (absM31 x.c1.a * absM31 y.c0.b)) := by
    rw [v_i47, Nat.cast_add, e_i45, e_i46]
  let i48 := U64.wrapping_mul d e
  have product_i48 : d.val * e.val ≤ 4611686009837453316 := by
    apply canonical_limb_product_bound
    · unfold P; omega
    · unfold P; omega
  -- S1 verifier:5442: mul no-wrap/no-underflow.
  have site_i48 : d.val * e.val < 18446744073709551616 := by omega
  have v_i48 : i48.val = d.val * e.val := by
    exact u64_mul_no_wrap d e site_i48
  have e_i48 : (i48.val : M31Exact) = (absM31 x.c1.b * absM31 y.c0.a) := by
    rw [v_i48, Nat.cast_mul, e_d, e_e]
  let i49 := U64.wrapping_add i47 i48
  -- S1 verifier:5443: add no-wrap/no-underflow.
  have site_i49 : i47.val + i48.val < 18446744073709551616 := by omega
  have v_i49 : i49.val = i47.val + i48.val := by
    exact u64_add_no_wrap i47 i48 site_i49
  have e_i49 : (i49.val : M31Exact) = ((((absM31 x.c0.a * absM31 y.c1.b) + (absM31 x.c0.b * absM31 y.c1.a)) + (absM31 x.c1.a * absM31 y.c0.b)) + (absM31 x.c1.b * absM31 y.c0.a)) := by
    rw [v_i49, Nat.cast_add, e_i47, e_i48]
  refine ⟨i24, i31, i41, i49, ?_, ?_⟩
  · simp only [aspis_r1_cost_probe.fast_pairing.canonical.Q.raw, qLimbs,
      array_four_0, array_four_1, array_four_2, array_four_3,
      bind_ok, bind_lift, pairing_raw_PP_value,
      aspis_r1_cost_probe.fast_pairing.canonical.Q.raw.closure.Insts.CoreOpsFunctionFnTupleU64U64.call,
      pairing_P_eq]
    rfl
  · unfold absRaw
    rw [e_i24, e_i31, e_i41, e_i49]
    ext <;> simp [absQM31, absCM31] <;> ring

#print axioms pairing_P_eq
#print axioms pairing_raw_PP_value
#print axioms array_four_0
#print axioms array_four_1
#print axioms array_four_2
#print axioms array_four_3
#print axioms pairing_raw_refines
end AspisRefine
