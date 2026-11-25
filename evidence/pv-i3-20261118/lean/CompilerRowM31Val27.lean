import CoreReduce
import FieldBounds
import ReturnTools
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

theorem P_val27 : aspis_core.field.P.val = 2147483647 := by simp [aspis_core.field.P]

set_option maxRecDepth 1000000 in
theorem prime_a27 : Nat.Prime 2147483647 := by norm_num

theorem prime_m31_27 : Nat.Prime 2147483647 := prime_a27

theorem reduce_u64_val27 (x : U64) (z : U32) (h : aspis_core.field.reduce_u64 x = ok z) :
    z.val = x.val % 2147483647 := by
  let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P) (U64.wrapping_shr x 31#u32)
  let x2 := U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P) (U64.wrapping_shr x1 31#u32)
  have h1 : x1.val = I1.fold31 x.val := I1.fold31_value x
  have h2 : x2.val = I1.fold31 (I1.fold31 x.val) := by rw [I1.fold31_value, h1]
  have hb := I1.fold31_second_bound (I1.fold31 x.val)
    (I1.fold31_first_bound x.val (by have := U64.le_max x; omega))
  have hn : x2.val < 2^UScalarTy.U32.numBits := by
    rw [h2]; change I1.fold31 (I1.fold31 x.val) < 4294967296; omega
  have hcst := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x2 hn
  have hv3 : (UScalar.cast .U32 x2).val = x2.val := hcst
  simp only [aspis_core.field.reduce_u64, lift, bind_ok] at h
  change (if UScalar.cast .U32 x2 ≥ aspis_core.field.P then ok (U32.wrapping_sub (UScalar.cast .U32 x2) aspis_core.field.P)
    else ok (UScalar.cast .U32 x2)) = ok z at h
  have u1 : x.val = I1.fold31 x.val + (x.val / 2147483648) * 2147483647 := by
    unfold I1.fold31; have := Nat.mod_add_div x.val 2147483648; omega
  have u2 : I1.fold31 x.val = I1.fold31 (I1.fold31 x.val) + (I1.fold31 x.val / 2147483648) * 2147483647 := by
    unfold I1.fold31; have := Nat.mod_add_div (x.val % 2147483648 + x.val / 2147483648) 2147483648; omega
  split_ifs at h with hg
  · have he := Result.ok_injective h
    have hg' : 2147483647 ≤ (UScalar.cast .U32 x2).val := by simpa [aspis_core.field.P, UScalar.le_equiv] using hg
    have hs := I1.sub32_no_wrap (UScalar.cast .U32 x2) aspis_core.field.P (by simpa [aspis_core.field.P] using hg')
    rw [← he, hs, P_val27]
    rw [hv3, h2]
    rw [hv3, h2] at hg'
    omega
  · have he := Result.ok_injective h
    have hg' : ¬ 2147483647 ≤ (UScalar.cast .U32 x2).val := by simpa [aspis_core.field.P, UScalar.le_equiv] using hg
    rw [← he, hv3, h2]
    rw [hv3, h2] at hg'
    omega

theorem m31_mul_val27 (a b z : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : aspis_core.field.M31.mul a b = ok z) : z.val = a.val * b.val % 2147483647 := by
  simp only [aspis_core.field.M31.mul, lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := I1.bind_returns _ _ _ h
  have hz := Result.ok_injective h
  have hv := reduce_u64_val27 _ _ hr
  rw [hz] at hv
  rw [hv, U64.wrapping_mul_val_eq, UScalar.size_def]
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  have : a.val * b.val < 18446744073709551616 := by
    have := Nat.mul_lt_mul'' ha hb; omega
  change a.val * b.val % 18446744073709551616 % 2147483647 = _
  rw [Nat.mod_eq_of_lt this]

theorem m31_sub_val27 (a b z : U32) (ha : a.val < 2147483647) (hb : b.val < 2147483647)
    (h : aspis_core.field.M31.sub a b = ok z) : z.val = (a.val + 2147483647 - b.val) % 2147483647 := by
  have hA : (U32.wrapping_add a aspis_core.field.P).val = a.val + 2147483647 := by
    rw [I1.add32_no_wrap]
    · simp [aspis_core.field.P]
    · simp [aspis_core.field.P]; omega
  have hs : (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val = a.val + 2147483647 - b.val := by
    rw [I1.sub32_no_wrap, hA]
    rw [hA]; omega
  simp only [aspis_core.field.M31.sub, lift, bind_ok] at h
  split_ifs at h with hg
  · have he := Result.ok_injective h
    have hg' : 2147483647 ≤ (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val := by
      simpa [aspis_core.field.P, UScalar.le_equiv] using hg
    rw [← he, I1.sub32_no_wrap _ _ (by simpa [aspis_core.field.P] using hg'), hs, P_val27]
    rw [hs] at hg'
    omega
  · have he := Result.ok_injective h
    have hg' : ¬ 2147483647 ≤ (U32.wrapping_sub (U32.wrapping_add a aspis_core.field.P) b).val := by
      simpa [aspis_core.field.P, UScalar.le_equiv] using hg
    rw [← he, hs]
    rw [hs] at hg'
    omega

theorem m31_one_val27 : aspis_core.field.M31.ONE.val = 1 := by
  unfold aspis_core.field.M31.ONE; rfl

theorem m31_zero_val27 : aspis_core.field.M31.ZERO.val = 0 := by
  unfold aspis_core.field.M31.ZERO; rfl

/-- A residue `o` with `o * (o - 1) = 0` is 0 or 1. -/
theorem bool27 (o : Nat) (ho : o < 2147483647) (h : o * ((o + 2147483647 - 1) % 2147483647) % 2147483647 = 0) :
    o = 0 ∨ o = 1 := by
  by_cases h0 : o = 0
  · exact Or.inl h0
  · have hm : (o + 2147483647 - 1) % 2147483647 = o - 1 := by omega
    rw [hm] at h
    have hd : 2147483647 ∣ o * (o - 1) := Nat.dvd_of_mod_eq_zero h
    rcases (Nat.Prime.dvd_mul prime_m31_27).1 hd with h1 | h1
    · have := Nat.eq_zero_of_dvd_of_lt h1 ho; omega
    · have := Nat.eq_zero_of_dvd_of_lt h1 (by omega); omega

theorem mul_zero_mod27 (a b : Nat) (ha : a < 2147483647) (hb : b < 2147483647) (h : a * b % 2147483647 = 0) :
    a = 0 ∨ b = 0 := by
  have hd : 2147483647 ∣ a * b := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.Prime.dvd_mul prime_m31_27).1 hd with h1 | h1
  · exact Or.inl (Nat.eq_zero_of_dvd_of_lt h1 ha)
  · exact Or.inr (Nat.eq_zero_of_dvd_of_lt h1 hb)

#print axioms prime_m31_27
#print axioms m31_mul_val27
#print axioms m31_sub_val27
#print axioms bool27
end I2
