/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientM31Refine

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- The mathematical shape of one emitted Mersenne fold. -/
def mersenneFold (n : Nat) : Nat := n % 2147483648 + n / 2147483648

/-- A fold preserves the residue because 2^31 = 1 in the unchanged model. -/
theorem mersenneFold_residue (n : Nat) :
    (mersenneFold n : M31Exact) = (n : M31Exact) := by
  have he := Nat.mod_add_div n 2147483648
  have hc := congrArg (fun k : Nat => (k : M31Exact)) he
  have hb : ((2147483648 : Nat) : M31Exact) = 1 := by
    change ((P + 1 : Nat) : ZMod P) = 1
    rw [Nat.cast_add, ZMod.natCast_self, Nat.cast_one, zero_add]
  simpa only [mersenneFold, Nat.cast_add, Nat.cast_mul, hb, one_mul] using hc

/-- S1 verifier:251, using the corrected mask bound and the u64 type bound. -/
theorem mersenneFold_u64_bound (n : Nat) (hn : n < 18446744073709551616) :
    mersenneFold n ≤ 10737418238 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold mersenneFold
  omega

/-- After the first fold the second is at most P+3 (the Rust comment's bound).
The quotient and remainder are correlated; independently maximizing both
would lose the sharp bound. -/
theorem mersenneFold_second_bound (n : Nat) (hn : n ≤ 10737418238) :
    mersenneFold n ≤ P + 3 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  have he := Nat.mod_add_div n 2147483648
  unfold mersenneFold P
  omega

/-- The shared bound for a product of canonical limbs widened to u64. -/
theorem canonical_limb_product_bound (a b : Nat) (ha : a < P) (hb : b < P) :
    a * b ≤ 4611686009837453316 := by
  have h := Nat.mul_le_mul
    (show a ≤ 2147483646 by unfold P at ha; omega)
    (show b ≤ 2147483646 by unfold P at hb; omega)
  exact h

/-- One fold below 2P² is at most 3P. This bound is used before the
fast-kmul/fast-square/lazy-horner subtraction of a partial fold. -/
theorem mersenneFold_twoPP_bound (n : Nat) (hn : n ≤ 9223372028264841218) :
    mersenneFold n ≤ 6442450941 := by
  have hr := Nat.mod_lt n (by decide : 0 < 2147483648)
  unfold mersenneFold
  omega

/-- Generic u64 addition: the caller supplies and discharges the S1 bound. -/
theorem u64_add_no_wrap (x y : U64) (h : x.val + y.val < 18446744073709551616) :
    (U64.wrapping_add x y).val = x.val + y.val := by
  rw [U64.wrapping_add_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

/-- S1 verifier:417/:422: even arbitrary widened u32 sums fit u64. -/
theorem u32_wide_sum_no_wrap (x y : U32) :
    (U64.wrapping_add (core.convert.num.FromU64U32.from x)
      (core.convert.num.FromU64U32.from y)).val = x.val + y.val := by
  rw [u64_add_no_wrap, core.convert.num.FromU64U32.from_val_eq,
    core.convert.num.FromU64U32.from_val_eq]
  rw [core.convert.num.FromU64U32.from_val_eq, core.convert.num.FromU64U32.from_val_eq]
  have hx := U32.le_max x
  have hy := U32.le_max y
  omega

/-- Generic u64 multiplication under an explicit natural-product bound. -/
theorem u64_mul_no_wrap (x y : U64) (h : x.val * y.val < 18446744073709551616) :
    (U64.wrapping_mul x y).val = x.val * y.val := by
  rw [U64.wrapping_mul_val_eq, UScalar.size_def]
  exact Nat.mod_eq_of_lt h

/-- S1 verifier:250 and :254: the shift count is 31, strictly below 64. -/
theorem u64_shr31_value (x : U64) :
    (U64.wrapping_shr x 31#u32).val = x.val / 2147483648 := by
  change (x.bv.ushiftRight (31 % 64)).toNat = _
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

/-- The emitted bit mask is remainder modulo 2^31. -/
theorem u64_maskP_value (x : U64) :
    (x &&& UScalar.cast .U64 aspis_core.field.P).val = x.val % 2147483648 := by
  rw [UScalar.val_and, U32.cast_U64_val_eq, emitted_P_val]
  change x.val &&& (2^31 - 1) = x.val % 2^31
  exact Nat.and_two_pow_sub_one_eq_mod _ _

/-- Each fold's no-wrap certificate is proved before its residue is used. -/
theorem u64_fold_value (x : U64) (h : mersenneFold x.val < 18446744073709551616) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = mersenneFold x.val := by
  have hb : (x &&& UScalar.cast .U64 aspis_core.field.P).val +
      (U64.wrapping_shr x 31#u32).val < 18446744073709551616 := by
    rw [u64_maskP_value, u64_shr31_value]
    exact h
  rw [u64_add_no_wrap _ _ hb, u64_maskP_value, u64_shr31_value]
  rfl

/-- S1 verifier:251: the first emitted fold cannot wrap for any u64 input. -/
theorem reduce_first_no_wrap (x : U64) :
    (U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)).val = mersenneFold x.val := by
  apply u64_fold_value
  have hb := mersenneFold_u64_bound x.val (by have := U64.le_max x; omega)
  omega

/-- S1 verifier:255: the second emitted fold cannot wrap. -/
theorem reduce_second_no_wrap (x : U64) :
    let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x 31#u32)
    (U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P)
      (U64.wrapping_shr x1 31#u32)).val = mersenneFold (mersenneFold x.val) := by
  dsimp only
  rw [u64_fold_value, reduce_first_no_wrap]
  rw [reduce_first_no_wrap]
  have hb := mersenneFold_second_bound (mersenneFold x.val)
    (mersenneFold_u64_bound x.val (by have := U64.le_max x; omega))
  change mersenneFold (mersenneFold x.val) < 18446744073709551616
  unfold P at hb
  omega

#print axioms mersenneFold_residue
#print axioms mersenneFold_u64_bound
#print axioms mersenneFold_second_bound
#print axioms canonical_limb_product_bound
#print axioms mersenneFold_twoPP_bound
#print axioms u64_add_no_wrap
#print axioms u32_wide_sum_no_wrap
#print axioms u64_mul_no_wrap
#print axioms u64_shr31_value
#print axioms u64_maskP_value
#print axioms u64_fold_value
#print axioms reduce_first_no_wrap
#print axioms reduce_second_no_wrap
end PVQM31
