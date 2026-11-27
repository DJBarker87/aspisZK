import FieldBounds
namespace I1
open Aeneas Aeneas.Std Result ProverAspis
set_option linter.unusedSimpArgs false

def fold31 (n : Nat) : Nat := n % 2147483648 + n / 2147483648

theorem fold31_first_bound (n : Nat) (hn : n < 18446744073709551616) :
    fold31 n ≤ 10737418238 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold fold31
  omega

theorem fold31_second_bound (n : Nat) (hn : n ≤ 10737418238) :
    fold31 n ≤ 2147483650 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  have he := Nat.mod_add_div n 2147483648
  unfold fold31
  omega

theorem shr31_value (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
  change (x.bv.ushiftRight (31 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem maskP_value (x : U64) :
    (x &&& UScalar.cast .U64 aspis_core.field.P).val = x.val % 2147483648 := by
  rw [UScalar.val_and, U32.cast_U64_val_eq]
  have hp : aspis_core.field.P.val = 2147483647 := by simp [aspis_core.field.P]
  rw [hp]
  change x.val &&& (2^31 - 1) = x.val % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem fold31_value (x : U64) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = fold31 x.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def, maskP_value, shr31_value]
  change fold31 x.val % 18446744073709551616 = fold31 x.val
  apply Nat.mod_eq_of_lt
  have hb := fold31_first_bound x.val (by have := U64.le_max x; omega)
  omega

theorem reduce_u64_canonical (x : U64) :
    ∃ z, aspis_core.field.reduce_u64 x = ok z ∧ CanonM z := by
  let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x 31#u32)
  let x2 := U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x1 31#u32)
  have h1 : x1.val = fold31 x.val := fold31_value x
  have h2 : x2.val = fold31 (fold31 x.val) := by
    rw [fold31_value, h1]
  have hb := fold31_second_bound (fold31 x.val)
    (fold31_first_bound x.val (by have := U64.le_max x; omega))
  have hn : x2.val < 2^UScalarTy.U32.numBits := by
    rw [h2]; change fold31 (fold31 x.val) < 4294967296; omega
  have hcst := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x2 hn
  have hc := conditional_sub_canonical (UScalar.cast .U32 x2) (by rw [hcst, h2]; omega)
  refine ⟨_, ?_, hc⟩
  simp only [aspis_core.field.reduce_u64, lift, bind_ok]
  change (if UScalar.cast .U32 x2 ≥ aspis_core.field.P then _ else _) = _
  split_ifs <;> rfl

theorem field_mul_canonical (x y z : M31)
    (h : aspis_core.field.M31.mul x y = ok z) : CanonM z := by
  simp only [aspis_core.field.M31.mul, lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  obtain ⟨s, hs, hc⟩ := reduce_u64_canonical _
  have he := Result.ok_injective (hs.symm.trans hr)
  have hz := Result.ok_injective h
  rwa [he, hz] at hc

#print axioms reduce_u64_canonical
#print axioms field_mul_canonical
end I1
