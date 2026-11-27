import AspisSemanticPoseidonBounds
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1

/-- Eliminate u64 wrapping subtraction symbolically before numeric bounds. -/
theorem state_u64_sub_no_wrap (x y : U64) (h : y.val ≤ x.val) :
    (U64.wrapping_sub x y).val = x.val-y.val := by
  rw [U64.wrapping_sub_val_eq]
  have hx := x.hSize
  have hy := y.hSize
  have he : x.val + (UScalar.size UScalarTy.U64-y.val) =
      (x.val-y.val)+UScalar.size UScalarTy.U64 := by omega
  rw [he,Nat.add_mod]
  simp only [Nat.mod_self,Nat.add_zero,Nat.mod_eq_of_lt (by omega :
    x.val-y.val < UScalar.size UScalarTy.U64)]

/-- Lane zero's add-P-then-subtract is exact, including zero old limbs. -/
theorem state_internal_zero_bound (s : U64) (x : U32)
    (hs : s.val ≤ 15 * 2147483646) (hx : x.val < 2147483647) :
    (U64.wrapping_add s (core.convert.num.FromU64U32.from aspis_core.field.P)).val =
      s.val + 2147483647 ∧
    (U64.wrapping_sub
      (U64.wrapping_add s (core.convert.num.FromU64U32.from aspis_core.field.P))
      (core.convert.num.FromU64U32.from x)).val = s.val + 2147483647 - x.val ∧
    s.val + 2147483647 - x.val < 2^62 := by
  have ha : (U64.wrapping_add s
      (core.convert.num.FromU64U32.from aspis_core.field.P)).val = s.val+2147483647 := by
    rw [U64.wrapping_add_val_eq,core.convert.num.FromU64U32.from_val_eq,emitted_P_val]
    apply Nat.mod_eq_of_lt
    rw [UScalar.size_def]
    change s.val+2147483647 < 18446744073709551616
    omega
  refine ⟨ha,?_,by omega⟩
  rw [state_u64_sub_no_wrap,ha,core.convert.num.FromU64U32.from_val_eq]
  rw [ha,core.convert.num.FromU64U32.from_val_eq]
  omega

#print axioms state_u64_sub_no_wrap
#print axioms state_internal_zero_bound
end AspisRefine.Semantic
