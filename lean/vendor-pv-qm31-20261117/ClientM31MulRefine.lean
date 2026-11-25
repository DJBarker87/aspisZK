/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientReduceRefine

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- S1 verifier:272: widening ANY u32 pair makes its product fit u64.
Canonicality is not required for this no-wrap fact. -/
theorem u32_wide_product_no_wrap (x y : U32) :
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y)).val =
      x.val * y.val := by
  rw [u64_mul_no_wrap, U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  rw [U32.cast_U64_val_eq, U32.cast_U64_val_eq]
  have hx := U32.le_max x
  have hy := U32.le_max y
  have hp := Nat.mul_le_mul hx hy
  change x.val * y.val ≤ 4294967295 * 4294967295 at hp
  omega

/-- Pinned emitted multiplication refines model multiplication.
In fact the reduction also canonicalizes noncanonical u32 operands. -/
theorem m31_mul_refines (x y : aspis_core.field.M31)
    (_hx : CanonM31 x) (_hy : CanonM31 y) :
    ∃ z, aspis_core.field.M31.mul x y = Result.ok z ∧
      CanonM31 z ∧ absM31 z = absM31 x * absM31 y := by
  obtain ⟨z, he, hz, ha⟩ := reduce_u64_refines
    (U64.wrapping_mul (UScalar.cast .U64 x) (UScalar.cast .U64 y))
  refine ⟨z, ?_, hz, ?_⟩
  · simp only [aspis_core.field.M31.mul, bind_lift, he, bind_ok]
  · rw [ha, u32_wide_product_no_wrap, Nat.cast_mul]
    rfl

#print axioms u32_wide_product_no_wrap
#print axioms m31_mul_refines
end PVQM31
