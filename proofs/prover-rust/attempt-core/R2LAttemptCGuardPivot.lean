import R2LAttemptExtraField
import R2LAttemptCWeightWrite

noncomputable section
namespace PTOP.R2L.C
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- All raw inputs: the native inverse remains partial; invalid indices fail
before it is called. -/
theorem guard_pivot_inverse_spec (column : Array aspis_core.field.M31 112#usize) (p : Usize) :
    prover.guard_pivot_inverse column p =
      if p.val<112 then aspis_core.field.M31.inv column[p.val]!
      else fail .arrayOutOfBounds := by
  unfold prover.guard_pivot_inverse
  by_cases hp : p.val<112
  · rw [I2.idx_ok29 column p hp,bind_ok,if_pos hp]
  · rw [guard_index_invalid column p (by change 112≤p.val;omega),bind_fail,if_neg hp]

/-- Canonical decoding keeps the assertion failure at zero explicit. -/
theorem guard_pivot_inverse_canonical (column : Array aspis_core.field.M31 112#usize) (p : Usize)
    (canonical : ∀ j,j<112 → CanonM31 column[j]!) :
    prover.guard_pivot_inverse column p =
      if p.val<112 then extraPivotInverseModel column[p.val]!
      else fail .arrayOutOfBounds := by
  rw [guard_pivot_inverse_spec]
  split
  · exact extra_pivot_inverse_word _ (canonical _ ‹_›)
  · rfl

/-- The source insertion branch supplies raw nonzero. Canonicality converts it
to field nonzero before invoking the inverse supplier. -/
theorem guard_pivot_inverse_nonzero (column : Array aspis_core.field.M31 112#usize) (p : Usize)
    (hp : p.val<112) (canonical : CanonM31 column[p.val]!)
    (nonzero : column[p.val]!≠aspis_core.field.M31.ZERO) :
    ∃ inverse, prover.guard_pivot_inverse column p=ok inverse ∧
      CanonM31 inverse ∧ absM31 inverse=(absM31 column[p.val]!)⁻¹ := by
  refine ⟨guardFieldWord (absM31 column[p.val]!)⁻¹,?_,guard_field_word_canonical _,guard_field_word_abs _⟩
  rw [guard_pivot_inverse_spec,if_pos hp,extra_pivot_inverse_word _ canonical]
  simp only [extraPivotInverseModel,nonzero,ite_false]

#print axioms guard_pivot_inverse_spec
#print axioms guard_pivot_inverse_canonical
#print axioms guard_pivot_inverse_nonzero
end PTOP.R2L.C
end
