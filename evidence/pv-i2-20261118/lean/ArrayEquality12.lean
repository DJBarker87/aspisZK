import StdMapRow12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis Aeneas.Std.WP
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false

theorem m31_ne_spec12 (x y : aspis_core.field.M31) :
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.ne x y ⦃ b => b ↔ x ≠ y ⦄ := by
  change core.cmp.PartialEq.ne.default aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq x y ⦃ bit => bit ↔ x ≠ y ⦄
  simp [core.cmp.PartialEq.ne.default,
    core.cmp.PartialEq.ne.trait_default,aspis_core.field.M31.Insts.CoreCmpPartialEqM31,
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31.eq,bind_ok,spec_ok]

theorem m31_array_ne_false12 {n : Usize} (a b : Aeneas.Std.Array aspis_core.field.M31 n)
    (h : core.array.equality.PartialEqArray.ne aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b = ok false) : a=b := by
  have spec := core.slice.cmp.PartialEqSlice.eq_homo_spec
    aspis_core.field.M31.Insts.CoreCmpPartialEqM31 (Array.to_slice a) (Array.to_slice b) m31_ne_spec12
  have spec' : core.array.equality.PartialEqArray.eq aspis_core.field.M31.Insts.CoreCmpPartialEqM31 a b ⦃ bit => bit ↔ Array.to_slice a = Array.to_slice b ⦄ := by
    simpa only [core.array.equality.PartialEqArray.eq,core.slice.cmp.PartialEqSlice.eq,Array.val_to_slice,Array.length_to_slice,Array.length,Array.property,↓reduceIte] using spec
  unfold core.array.equality.PartialEqArray.ne at h
  obtain ⟨bit,hbit,h⟩ := I1.bind_returns _ _ _ h
  cases bit
  · simp at h
  · rw [hbit] at spec'
    have eq := ((spec_ok true).mp spec').mp rfl
    apply Aeneas.Std.Array.ext
    simpa only [Array.val_to_slice] using congrArg Slice.val eq

#print axioms m31_ne_spec12
#print axioms m31_array_ne_false12
end I2
