import Pieces
namespace I1
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP

theorem block_add_canonical (a b z : U32) (ha : CanonM a) (hb : CanonM b)
    (h : aspis_r0_block_writer_copies.m31_add a b = ok z) : CanonM z := by
  have he : aspis_r0_block_writer_copies.m31_add a b = aspis_core.field.M31.add a b := by
    simp only [aspis_r0_block_writer_copies.m31_add, aspis_core.field.M31.add,
      aspis_r0_block_writer_copies.P, aspis_core.field.P, lift, bind_ok]
  exact field_add_canonical a b z ha hb (he ▸ h)

theorem writer_sub_canonical (a b z : U32) (ha : CanonM a) (hb : CanonM b)
    (h : aspis_r0_writer_copies.m31_sub a b = ok z) : CanonM z := by
  have he : aspis_r0_writer_copies.m31_sub a b = aspis_core.field.M31.sub a b := by
    simp only [aspis_r0_writer_copies.m31_sub, aspis_core.field.M31.sub,
      aspis_r0_writer_copies.P, aspis_core.field.P, lift, bind_ok]
  exact field_sub_canonical a b z ha hb (he ▸ h)

/-- The summation is not normalized: only its returned accumulator is reduced. -/
theorem int_part_sum_canonical (a : Array U32 16#usize) (z : U32)
    (h : aspis_r0_poseidon_copy.int_part_sum a = ok z) : CanonM z := by
  unfold aspis_r0_poseidon_copy.int_part_sum at h
  obtain ⟨acc, _, h⟩ := bind_returns _ _ _ h
  simp only [lift, bind_ok] at h
  obtain ⟨r, hr, h⟩ := bind_returns _ _ _ h
  have hb := rem_p_bound _ _ r (by simp [aspis_r0_poseidon_copy.P, UScalar.cast_val_eq]) hr
  have he := Result.ok_injective h
  rw [← he]
  exact narrow_canonical r hb

#print axioms block_add_canonical
#print axioms writer_sub_canonical
#print axioms int_part_sum_canonical
end I1
