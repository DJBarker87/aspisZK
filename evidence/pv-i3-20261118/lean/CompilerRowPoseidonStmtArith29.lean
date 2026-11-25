import CompilerRowPoseidonPerm2_25
import ClientM31MulRefine
import ClientM31Refine
noncomputable section
namespace I2
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

/-! Value semantics of the statement-side field operations (`aspis_core.field`), stated on the
natural-number values of the emitted `U32` words.  Nothing here evaluates a Poseidon term. -/

theorem stmt_reduce_u64_val29 (x : U64) (y : U32) (h : aspis_core.field.reduce_u64 x = ok y) :
    y.val = x.val % pM25 ∧ y.val < pM25 := by
  obtain ⟨y', he, hc, ha⟩ := reduce_u64_refines x
  have hy : y' = y := Result.ok_injective (he.symm.trans h)
  subst hy
  have hc' : y'.val < pM25 := hc
  have hv : ((y'.val : Nat) : AspisV8R15.ExactTowerBase.M31Exact) = ((x.val : Nat) : AspisV8R15.ExactTowerBase.M31Exact) := ha
  have h2 := (ZMod.natCast_eq_natCast_iff' y'.val x.val _).mp hv
  refine ⟨?_, hc'⟩
  have h3 : y'.val % pM25 = x.val % pM25 := h2
  rw [← h3]
  exact (Nat.mod_eq_of_lt hc').symm

theorem stmt_reduce_u62_val29 (x : U64) (y : U32) (h : aspis_core.field.M31.reduce_u62 x = ok y) :
    y.val = x.val % pM25 ∧ y.val < pM25 := by
  unfold aspis_core.field.M31.reduce_u62 at h
  obtain ⟨i, hi, h⟩ := I1.bind_returns _ _ _ h
  have := Result.ok_injective h
  subst this
  exact stmt_reduce_u64_val29 x i hi

theorem stmt_mul_val29 (a b z : U32) (h : aspis_core.field.M31.mul a b = ok z) :
    z.val = (a.val * b.val) % pM25 ∧ z.val < pM25 := by
  simp only [aspis_core.field.M31.mul, lift, bind_ok] at h
  have hv := u32_wide_product_no_wrap a b
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  have hz := Result.ok_injective h
  subst hz
  have := stmt_reduce_u64_val29 _ r hr
  rw [hv] at this
  exact this

theorem stmt_add_val29 (a b z : U32) (ha : a.val < pM25) (hb : b.val < pM25)
    (h : aspis_core.field.M31.add a b = ok z) :
    z.val = (a.val + b.val) % pM25 ∧ z.val < pM25 := by
  obtain ⟨z', he, hc, hab⟩ := m31_add_refines a b ha hb
  have hz : z' = z := Result.ok_injective (he.symm.trans h)
  subst hz
  have hc' : z'.val < pM25 := hc
  have hv : ((z'.val : Nat) : AspisV8R15.ExactTowerBase.M31Exact) =
      ((a.val + b.val : Nat) : AspisV8R15.ExactTowerBase.M31Exact) := by
    rw [Nat.cast_add]; exact hab
  have h2 := (ZMod.natCast_eq_natCast_iff' z'.val (a.val + b.val) _).mp hv
  refine ⟨?_, hc'⟩
  have h3 : z'.val % pM25 = (a.val + b.val) % pM25 := h2
  rw [← h3]
  exact (Nat.mod_eq_of_lt hc').symm

theorem stmt_pow5_val29 (x z : U32) (h : aspis_statement.poseidon2.pow5 x = ok z) :
    z.val = pow5Nat25 x.val ∧ z.val < pM25 := by
  unfold aspis_statement.poseidon2.pow5 at h
  obtain ⟨a, ha, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨b, hb, h⟩ := I1.bind_returns _ _ _ h
  have va := stmt_mul_val29 _ _ _ ha
  have vb := stmt_mul_val29 _ _ _ hb
  have vz := stmt_mul_val29 _ _ _ h
  refine ⟨?_, vz.2⟩
  unfold pow5Nat25
  rw [vz.1, vb.1, va.1]

theorem wadd_val29 (x y : U64) :
    (U64.wrapping_add x y).val = (x.val + y.val) % 18446744073709551616 := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]
  rfl

theorem wsub_val29 (x y : U64) (h : y.val ≤ x.val) : (U64.wrapping_sub x y).val = x.val - y.val :=
  wsub64_25 x y h

/-- The four-term sum shape every `mat4_lazy_values` output uses. -/
theorem sum4_val29 (w x y z : U64) (hw : w.val < 1099511627776) (hx : x.val < 1099511627776)
    (hy : y.val < 1099511627776) (hz : z.val < 1099511627776) :
    (((w.wrapping_add x).wrapping_add y).wrapping_add z).val = w.val + x.val + y.val + z.val := by
  simp only [wadd_val29]
  omega

theorem mat4_lazy_val29 (a b c d : U32) (m : Array U32 4#usize)
    (h : aspis_statement.poseidon2.mat4_lazy_values a b c d = ok m) :
    ∃ x0 x1 x2 x3 : U32, m.val = [x0, x1, x2, x3] ∧
      x0.val = mat4Nat25 0 a.val b.val c.val d.val ∧ x1.val = mat4Nat25 1 a.val b.val c.val d.val ∧
      x2.val = mat4Nat25 2 a.val b.val c.val d.val ∧ x3.val = mat4Nat25 3 a.val b.val c.val d.val := by
  simp only [aspis_statement.poseidon2.mat4_lazy_values, lift, bind_ok] at h
  obtain ⟨i5, h5, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i12, h12, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i19, h19, h⟩ := I1.bind_returns _ _ _ h
  obtain ⟨i26, h26, h⟩ := I1.bind_returns _ _ _ h
  have he := Result.ok_injective h
  have ha := U32.le_max a
  have hb := U32.le_max b
  have hc := U32.le_max c
  have hd := U32.le_max d
  have ca := cast64_25 a
  have cb := cast64_25 b
  have cc := cast64_25 c
  have cd := cast64_25 d
  have c2 : (2#u64).val = 2 := rfl
  have c3 : (3#u64).val = 3 := rfl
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
  have v5 := stmt_reduce_u62_val29 _ _ h5
  have v12 := stmt_reduce_u62_val29 _ _ h12
  have v19 := stmt_reduce_u62_val29 _ _ h19
  have v26 := stmt_reduce_u62_val29 _ _ h26
  rw [sum4_val29 _ _ _ _ (by rw [m2a]; omega) (by rw [m3b]; omega) (by rw [cc]; omega) (by rw [cd]; omega),
    m2a, m3b, cc, cd] at v5
  rw [sum4_val29 _ _ _ _ (by rw [ca]; omega) (by rw [m2b]; omega) (by rw [m3c]; omega) (by rw [cd]; omega),
    ca, m2b, m3c, cd] at v12
  rw [sum4_val29 _ _ _ _ (by rw [ca]; omega) (by rw [cb]; omega) (by rw [m2c]; omega) (by rw [m3d]; omega),
    ca, cb, m2c, m3d] at v19
  rw [sum4_val29 _ _ _ _ (by rw [m3a]; omega) (by rw [cb]; omega) (by rw [cc]; omega) (by rw [m2d]; omega),
    m3a, cb, cc, m2d] at v26
  refine ⟨i5, i12, i19, i26, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← he]; rfl
  · unfold mat4Nat25; exact v5.1
  · unfold mat4Nat25; exact v12.1
  · unfold mat4Nat25; exact v19.1
  · unfold mat4Nat25; exact v26.1

#print axioms stmt_pow5_val29
#print axioms stmt_add_val29
#print axioms mat4_lazy_val29
end I2
