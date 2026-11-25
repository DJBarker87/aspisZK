import BlockOutput
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The modulus of the writer's M31 arithmetic as a natural number. -/
abbrev pM25 : Nat := 2147483647

theorem rem_p_val25 (x p y : U64) (hp : p.val = 2147483647)
    (h : x % p = ok y) : y.val = x.val % 2147483647 := by
  have hs := UScalar.rem_spec x (y := p) (by omega)
  rw [h] at hs
  have he := (Aeneas.Std.WP.spec_ok _).mp hs
  change y.val = x.val % p.val at he
  rw [he, hp]

theorem cast_small25 (x : U64) (hx : x.val < 2147483647) :
    (UScalar.cast .U32 x).val = x.val := by
  rw [UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x (by change x.val < 4294967296; omega)]

theorem wadd64_25 (x y : U64) (h : x.val + y.val < 18446744073709551616) :
    (U64.wrapping_add x y).val = x.val + y.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem wmul64_25 (x y : U64) (h : x.val * y.val < 18446744073709551616) :
    (U64.wrapping_mul x y).val = x.val * y.val := by
  rw [U64.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using h)

theorem castP25 : (UScalar.cast .U64 aspis_r0_poseidon_copy.P).val = 2147483647 := by
  simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]

theorem cast64_25 (a : U32) : (UScalar.cast .U64 a).val = a.val := by
  have := U32.le_max a
  simp [UScalar.cast_val_eq]
  omega

/-- The emitted writer addition returns the residue of the exact sum. No canonicity hypothesis. -/
theorem poseidon_add_val25 (a b z : U32)
    (h : aspis_r0_poseidon_copy.m31_add a b = ok z) : z.val = (a.val + b.val) % pM25 := by
  simp only [aspis_r0_poseidon_copy.m31_add, lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  have hv := rem_p_val25 _ _ r castP25 hr
  have he := Result.ok_injective h
  have hb : r.val < 2147483647 := by rw [hv]; exact Nat.mod_lt _ (by omega)
  have ha := U32.le_max a
  have hb2 := U32.le_max b
  have hs := wadd64_25 (UScalar.cast .U64 a) (UScalar.cast .U64 b)
    (by rw [cast64_25, cast64_25]; omega)
  rw [← he, cast_small25 r hb, hv, hs, cast64_25, cast64_25]

theorem poseidon_mul_val25 (a b z : U32)
    (h : aspis_r0_poseidon_copy.m31_mul a b = ok z) : z.val = (a.val * b.val) % pM25 := by
  simp only [aspis_r0_poseidon_copy.m31_mul, lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  have hv := rem_p_val25 _ _ r castP25 hr
  have he := Result.ok_injective h
  have hb : r.val < 2147483647 := by rw [hv]; exact Nat.mod_lt _ (by omega)
  have ha := U32.le_max a
  have hb2 := U32.le_max b
  have hs := wmul64_25 (UScalar.cast .U64 a) (UScalar.cast .U64 b)
    (by rw [cast64_25, cast64_25]; exact lt_of_le_of_lt (Nat.mul_le_mul ha hb2) (by norm_num))
  rw [← he, cast_small25 r hb, hv, hs, cast64_25, cast64_25]

/-- The writer's fifth power as the emitted three multiplications. -/
def pow5Nat25 (x : Nat) : Nat := ((x * x % pM25) * (x * x % pM25) % pM25 * x) % pM25

theorem pow5Nat_eq25 (x : Nat) : pow5Nat25 x = x ^ 5 % pM25 := by
  unfold pow5Nat25
  have h1 : x * x % pM25 ≡ x * x [MOD pM25] := Nat.mod_modEq _ _
  have h2 : (x * x % pM25) * (x * x % pM25) % pM25 ≡ (x * x) * (x * x) [MOD pM25] :=
    (Nat.mod_modEq _ _).trans (h1.mul h1)
  have h3 := h2.mul_right x
  have : x ^ 5 = (x * x) * (x * x) * x := by ring
  rw [this]
  exact h3

theorem pow5_val25 (x z : U32) (h : aspis_r0_poseidon_copy.pow5 x = ok z) :
    z.val = pow5Nat25 x.val := by
  unfold aspis_r0_poseidon_copy.pow5 at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have va := poseidon_mul_val25 _ _ _ ha
  have vb := poseidon_mul_val25 _ _ _ hb
  have vz := poseidon_mul_val25 _ _ _ h
  unfold pow5Nat25
  rw [vz, vb, va]

/-- The 4x4 external block matrix row k. -/
def mat4Nat25 (k a b c d : Nat) : Nat :=
  match k with
  | 0 => (2 * a + 3 * b + c + d) % pM25
  | 1 => (a + 2 * b + 3 * c + d) % pM25
  | 2 => (a + b + 2 * c + 3 * d) % pM25
  | _ => (3 * a + b + c + 2 * d) % pM25

theorem mulc25 (x : U32) (k : U64) (hk : k.val ≤ 3) :
    (U64.wrapping_mul k (UScalar.cast .U64 x)).val = k.val * x.val := by
  have := U32.le_max x
  rw [wmul64_25 _ _ (by rw [cast64_25]; nlinarith), cast64_25]

theorem addb25 (x y : U64) (hx : x.val < 1152921504606846976) (hy : y.val < 1152921504606846976) :
    (U64.wrapping_add x y).val = x.val + y.val := wadd64_25 x y (by omega)

theorem castb25 (a : U32) : (UScalar.cast .U64 a).val < 1099511627776 := by
  rw [cast64_25]; have := U32.le_max a; omega

theorem mat4_val25 (a b c d : U32) (m : Array U32 4#usize)
    (h : aspis_r0_poseidon_copy.mat4 a b c d = ok m) :
    ∃ x0 x1 x2 x3 : U32, m.val = [x0, x1, x2, x3] ∧
      x0.val = mat4Nat25 0 a.val b.val c.val d.val ∧ x1.val = mat4Nat25 1 a.val b.val c.val d.val ∧
      x2.val = mat4Nat25 2 a.val b.val c.val d.val ∧ x3.val = mat4Nat25 3 a.val b.val c.val d.val := by
  simp only [aspis_r0_poseidon_copy.mat4, lift, bind_ok] at h
  obtain ⟨i5, h5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i12, h12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i19, h19, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i26, h26, h⟩ := I1.bind_returns _ _ _ h
  have he := Result.ok_injective h
  have ha := U32.le_max a
  have hb := U32.le_max b
  have hc := U32.le_max c
  have hd := U32.le_max d
  have rp := castP25
  have ca := cast64_25 a
  have cb := cast64_25 b
  have cc := cast64_25 c
  have cd := cast64_25 d
  have c2 : (2#u64).val = 2 := rfl
  have c3 : (3#u64).val = 3 := rfl
  have hn : ∀ (x : U64) (y : Nat), x.val = y % 2147483647 → (UScalar.cast .U32 x).val = y % 2147483647 := by
    intro x y hx
    rw [cast_small25 x (by rw [hx]; exact Nat.mod_lt _ (by omega)), hx]
  have v5 := rem_p_val25 _ _ i5 rp h5
  have v12 := rem_p_val25 _ _ i12 rp h12
  have v19 := rem_p_val25 _ _ i19 rp h19
  have v26 := rem_p_val25 _ _ i26 rp h26
  have k2 : (2#u64).val ≤ 3 := by decide
  have k3 : (3#u64).val ≤ 3 := by decide
  have m2a := mulc25 a 2#u64 k2
  have m3a := mulc25 a 3#u64 k3
  have m2b := mulc25 b 2#u64 k2
  have m3b := mulc25 b 3#u64 k3
  have m2c := mulc25 c 2#u64 k2
  have m3c := mulc25 c 3#u64 k3
  have m2d := mulc25 d 2#u64 k2
  have m3d := mulc25 d 3#u64 k3
  simp only [c2, c3] at m2a m3a m2b m3b m2c m3c m2d m3d
  have vd : ∀ w x y z : U64, w.val < 1099511627776 → x.val < 1099511627776 → y.val < 1099511627776 →
      z.val < 1099511627776 →
      (((w.wrapping_add x).wrapping_add y).wrapping_add z).val = w.val + x.val + y.val + z.val := by
    intro w x y z hw hx hy hz
    have h1 := addb25 w x (by omega) (by omega)
    have h2 := addb25 (w.wrapping_add x) y (by omega) (by omega)
    have h3 := addb25 ((w.wrapping_add x).wrapping_add y) z (by omega) (by omega)
    rw [h3, h2, h1]
  have v5' : i5.val = (2 * a.val + 3 * b.val + c.val + d.val) % 2147483647 := by
    rw [v5, vd _ _ _ _ (by rw [m2a]; omega) (by rw [m3b]; omega) (by rw [cc]; omega) (by rw [cd]; omega),
      m2a, m3b, cc, cd]
  have v12' : i12.val = (a.val + 2 * b.val + 3 * c.val + d.val) % 2147483647 := by
    rw [v12, vd _ _ _ _ (by rw [ca]; omega) (by rw [m2b]; omega) (by rw [m3c]; omega) (by rw [cd]; omega),
      ca, m2b, m3c, cd]
  have v19' : i19.val = (a.val + b.val + 2 * c.val + 3 * d.val) % 2147483647 := by
    rw [v19, vd _ _ _ _ (by rw [ca]; omega) (by rw [cb]; omega) (by rw [m2c]; omega) (by rw [m3d]; omega),
      ca, cb, m2c, m3d]
  have v26' : i26.val = (3 * a.val + b.val + c.val + 2 * d.val) % 2147483647 := by
    rw [v26, vd _ _ _ _ (by rw [m3a]; omega) (by rw [cb]; omega) (by rw [cc]; omega) (by rw [m2d]; omega),
      m3a, cb, cc, m2d]
  refine ⟨UScalar.cast .U32 i5, UScalar.cast .U32 i12, UScalar.cast .U32 i19, UScalar.cast .U32 i26, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← he]; rfl
  · unfold mat4Nat25; exact hn _ _ v5'
  · unfold mat4Nat25; exact hn _ _ v12'
  · unfold mat4Nat25; exact hn _ _ v19'
  · unfold mat4Nat25; exact hn _ _ v26'

end I2
