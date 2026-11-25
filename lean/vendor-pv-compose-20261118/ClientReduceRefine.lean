/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientMersenneFold

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis
open AspisV8R15.ExactTowerBase

/-- Total refinement of the pinned helper, for EVERY u64 input. S1 :258 uses
m31_cond_sub_no_wrap; the two folds and the narrowing cast lose no value. -/
theorem reduce_u64_refines (x : U64) :
    ∃ y, aspis_core.field.reduce_u64 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M31Exact) := by
  let x1 := U64.wrapping_add (x &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x 31#u32)
  let x2 := U64.wrapping_add (x1 &&& UScalar.cast .U64 aspis_core.field.P)
    (U64.wrapping_shr x1 31#u32)
  have hv : x2.val = mersenneFold (mersenneFold x.val) := reduce_second_no_wrap x
  have hb := mersenneFold_second_bound (mersenneFold x.val)
    (mersenneFold_u64_bound x.val (by have := U64.le_max x; omega))
  have hn : x2.val < 2^UScalarTy.U32.numBits := by
    rw [hv]
    change mersenneFold (mersenneFold x.val) < 4294967296
    unfold P at hb
    omega
  have hcst := UScalar.cast_val_mod_pow_of_inBounds_eq .U32 x2 hn
  have hc := m31_cond_sub (UScalar.cast .U32 x2) (by
    rw [hcst, hv]
    unfold P at *
    omega)
  refine ⟨_, ?_, hc.1, ?_⟩
  · simp only [aspis_core.field.reduce_u64, bind_lift]
    change (if UScalar.cast .U32 x2 ≥ aspis_core.field.P then _ else _) = _
    split_ifs <;> rfl
  · rw [hc.2, hcst, hv, mersenneFold_residue, mersenneFold_residue]

/-- The public full-width wrapper has the same total contract. -/
theorem m31_reduce_u64_refines (x : U64) :
    ∃ y, aspis_core.field.M31.reduce_u64 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M31Exact) := by
  obtain ⟨y, he, hy, ha⟩ := reduce_u64_refines x
  exact ⟨y, by simp only [aspis_core.field.M31.reduce_u64, he, bind_ok], hy, ha⟩

/-- Rust's named input precondition is value < 2^62 (a debug assertion,
not present in the emission). No stronger caller precondition is needed. -/
theorem m31_reduce_u62_refines (x : U64) (_hx : x.val < 2^62) :
    ∃ y, aspis_core.field.M31.reduce_u62 x = Result.ok y ∧
      CanonM31 y ∧ absM31 y = (x.val : M31Exact) := by
  obtain ⟨y, he, hy, ha⟩ := reduce_u64_refines x
  exact ⟨y, by simp only [aspis_core.field.M31.reduce_u62, he, bind_ok], hy, ha⟩

#print axioms reduce_u64_refines
#print axioms m31_reduce_u64_refines
#print axioms m31_reduce_u62_refines
end PVQM31
