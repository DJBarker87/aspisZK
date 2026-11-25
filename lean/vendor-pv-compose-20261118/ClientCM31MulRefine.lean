/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientM31MulRefine
import ClientTowerAddRefine

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- Generic u64 subtraction under its S1 order bound. -/
theorem u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val - y.val := by
  rw [U64.wrapping_sub_val_eq, UScalar.size_def]
  change (x.val + (18446744073709551616 - y.val)) % 18446744073709551616 = _
  have hx := U64.le_max x
  have hy := U64.le_max y
  have he : x.val + (18446744073709551616 - y.val) =
      (x.val - y.val) + 18446744073709551616 := by omega
  rw [he, Nat.add_mod]
  have hb : x.val - y.val < 18446744073709551616 := by omega
  simp only [Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hb]

/-- Canonical pair sums are at most 2(P-1). -/
theorem canon_pair_sum_bound (x y : aspis_core.field.M31)
    (hx : CanonM31 x) (hy : CanonM31 y) :
    x.val + y.val ≤ 4294967292 := by
  unfold CanonM31 P at hx hy
  omega

/-- S1 verifier:417, :422, :423: both widened sums and their product fit. -/
theorem cm31_mul_lazy_value (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) :
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
        (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_add (core.convert.num.FromU64U32.from y.a)
        (core.convert.num.FromU64U32.from y.b))).val =
      (x.a.val + x.b.val) * (y.a.val + y.b.val) := by
  have ha := canon_pair_sum_bound x.a x.b hx.1 hx.2
  have hb := canon_pair_sum_bound y.a y.b hy.1 hy.2
  rw [u64_mul_no_wrap, u32_wide_sum_no_wrap, u32_wide_sum_no_wrap]
  rw [u32_wide_sum_no_wrap, u32_wide_sum_no_wrap]
  have hp := Nat.mul_le_mul ha hb
  omega

/-- Pinned emitted CM31 multiplication, composed through the total reducer. -/
theorem cm31_mul_refines (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) :
    ∃ z, aspis_core.field.CM31.mul x y = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x * absCM31 y := by
  obtain ⟨m0, h0, c0, e0⟩ := m31_mul_refines x.a y.a hx.1 hy.1
  obtain ⟨m1, h1, c1, e1⟩ := m31_mul_refines x.b y.b hx.2 hy.2
  obtain ⟨m2, h2, c2, e2⟩ := m31_reduce_u64_refines
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
        (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_add (core.convert.num.FromU64U32.from y.a)
        (core.convert.num.FromU64U32.from y.b)))
  rw [cm31_mul_lazy_value x y hx hy, Nat.cast_mul, Nat.cast_add, Nat.cast_add] at e2
  obtain ⟨a, ha, ca, ea⟩ := m31_sub_refines m0 m1 c0 c1
  obtain ⟨t, ht, ct, et⟩ := m31_sub_refines m2 m0 c2 c0
  obtain ⟨b, hb, cb, eb⟩ := m31_sub_refines t m1 ct c1
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.mul, bind_lift, h0, h1, h2, ha, ht, hb, bind_ok]
  · simp only [absM31] at ea eb et e0 e1 e2
    ext <;> simp [absCM31, ea, eb, et, e0, e1, e2, absM31] <;> ring

/-- S1 verifier:390, :393, :395, :396: (a+b)(a+P-b) is nonnegative and fits u64. -/
theorem cm31_square_lazy_value (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
        (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_sub
        (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
          (core.convert.num.FromU64U32.from aspis_core.field.P))
        (core.convert.num.FromU64U32.from x.b))).val =
      (x.a.val + x.b.val) * (x.a.val + P - x.b.val) := by
  have ha := hx.1
  have hb := hx.2
  unfold CanonM31 P at ha hb
  have hs := u32_wide_sum_no_wrap x.a x.b
  have ht : (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
      (core.convert.num.FromU64U32.from aspis_core.field.P)).val = x.a.val + P := by
    rw [u32_wide_sum_no_wrap, emitted_P_val]
  have hu : (U64.wrapping_sub
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
        (core.convert.num.FromU64U32.from aspis_core.field.P))
      (core.convert.num.FromU64U32.from x.b)).val = x.a.val + P - x.b.val := by
    rw [u64_sub_no_wrap, ht, core.convert.num.FromU64U32.from_val_eq]
    rw [ht, core.convert.num.FromU64U32.from_val_eq]
    unfold P
    omega
  rw [u64_mul_no_wrap, hs, hu]
  rw [hs, hu]
  have h1 : x.a.val + x.b.val ≤ 4294967292 := by omega
  have h2 : x.a.val + P - x.b.val ≤ 4294967293 := by unfold P; omega
  have hp := Nat.mul_le_mul h1 h2
  omega

/-- Pinned specialized CM31 square, rather than replacing it by CM31.mul. -/
theorem cm31_square_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, aspis_core.field.CM31.square x = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x ^ 2 := by
  obtain ⟨a, ha, ca, ea⟩ := m31_reduce_u64_refines
    (U64.wrapping_mul
      (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
        (core.convert.num.FromU64U32.from x.b))
      (U64.wrapping_sub
        (U64.wrapping_add (core.convert.num.FromU64U32.from x.a)
          (core.convert.num.FromU64U32.from aspis_core.field.P))
        (core.convert.num.FromU64U32.from x.b)))
  rw [cm31_square_lazy_value x hx, Nat.cast_mul,
    Nat.cast_sub (by have := hx.2; unfold CanonM31 at this; omega),
    Nat.cast_add, Nat.cast_add, ZMod.natCast_self, add_zero] at ea
  obtain ⟨m, hm, cm, em⟩ := m31_mul_refines x.a x.b hx.1 hx.2
  obtain ⟨b, hb, cb, eb⟩ := m31_double_refines m cm
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.square, bind_lift, ha, hm, hb, bind_ok]
  · simp only [absM31] at ea eb em
    ext <;> simp [pow_two, absCM31, ea, eb, em, absM31] <;> ring

/-- Scalar embedding used in CM31.mul_m31, in the existing tower. -/
theorem cm31_mul_m31_refines (x : aspis_core.field.CM31) (y : aspis_core.field.M31)
    (hx : CanonCM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.CM31.mul_m31 x y = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x * (algebraMap M31Exact CM31Exact (absM31 y)) := by
  obtain ⟨a, ha, ca, ea⟩ := m31_mul_refines x.a y hx.1 hy
  obtain ⟨b, hb, cb, eb⟩ := m31_mul_refines x.b y hx.2 hy
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.mul_m31, ha, hb, bind_ok]
  · ext <;> simp [absCM31, ea, eb]

/-- Scalar multiplication in the deployed quartic carrier. -/
theorem qm31_mul_m31_refines (x : aspis_core.field.QM31) (y : aspis_core.field.M31)
    (hx : CanonQM31 x) (hy : CanonM31 y) :
    ∃ z, aspis_core.field.QM31.mul_m31 x y = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x *
        (algebraMap CM31Exact QM31Exact (algebraMap M31Exact CM31Exact (absM31 y))) := by
  obtain ⟨a, ha, ca, ea⟩ := cm31_mul_m31_refines x.c0 y hx.1 hy
  obtain ⟨b, hb, cb, eb⟩ := cm31_mul_m31_refines x.c1 y hx.2 hy
  refine ⟨⟨a,b⟩, ?_, ⟨ca,cb⟩, ?_⟩
  · simp only [aspis_core.field.QM31.mul_m31, ha, hb, bind_ok]
  · ext <;> simp [absQM31, ea, eb]

/-- The emitted embedding is the existing tower's algebra map. -/
theorem qm31_from_cm31_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, aspis_core.field.QM31.from_cm31 x = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = algebraMap CM31Exact QM31Exact (absCM31 x) := by
  refine ⟨⟨x, aspis_core.field.CM31.ZERO⟩, ?_, ⟨hx, cm31_zero_canon⟩, ?_⟩
  · rfl
  · ext <;> simp [absQM31, absCM31_zero]

#print axioms u64_sub_no_wrap
#print axioms canon_pair_sum_bound
#print axioms cm31_mul_lazy_value
#print axioms cm31_mul_refines
#print axioms cm31_square_lazy_value
#print axioms cm31_square_refines
#print axioms cm31_mul_m31_refines
#print axioms qm31_mul_m31_refines
#print axioms qm31_from_cm31_refines
end PVQM31
