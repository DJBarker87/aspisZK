import AspisMerkleLeaves

/-! The emitted array-array comparison is defined in Aeneas, not an external
axiom. Its exact semantics require no contract hypothesis. -/
set_option autoImplicit false
namespace AspisRefine.Merkle
open Aeneas Aeneas.Std AspisX1 Aeneas.Std.WP

theorem byte_array_eq (a b : DigestBytes) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b
      ⦃ out => out ↔ a = b ⦄ := by
  have h := core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8
    a.to_slice b.to_slice (by intro x y; simp [core.cmp.PartialEqU8, core.cmp.impls.PartialEqU8.ne])
  simpa [core.slice.cmp.PartialEqSlice.eq,
    core.array.equality.PartialEqArray.eq, Array.to_slice, Slice.eq_iff,
    Array.eq_iff, Slice.length, Array.length] using h

theorem byte_array_ne (a b : DigestBytes) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b
      ⦃ out => out ↔ a ≠ b ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  apply spec_bind (byte_array_eq a b)
  intro out hout
  simp only [spec_ok]
  cases out <;> simp_all

#print axioms byte_array_eq
#print axioms byte_array_ne
end AspisRefine.Merkle
