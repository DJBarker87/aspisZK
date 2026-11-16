import AspisPreparedPowers

namespace AspisRefine.Relation
open Aeneas Aeneas.Std

/-- Both actual Prepared.new branches have fixed u8 row successors. -/
theorem prepared_sampler_rows_no_wrap :
    (U8.wrapping_add 31#u8 1#u8).val = 32 ∧
    (U8.wrapping_add 30#u8 1#u8).val = 31 := by decide

/-- The second-alpha vector capacity is width-generic and non-wrapping. -/
theorem second_alpha_capacity_no_wrap :
    (Usize.wrapping_add 32#usize 224#usize).val = 256 := by
  have hs : 1024 < UScalar.size .Usize := by
    simp only [UScalar.size_def,UScalarTy.Usize_numBits_eq]
    cases System.Platform.numBits_eq <;> simp_all
  rw [Usize.wrapping_add_val_eq]
  simp only [show (32#usize).val = 32 from by scalar_tac,
    show (224#usize).val = 224 from by scalar_tac]
  exact Nat.mod_eq_of_lt (by omega)

#print axioms prepared_sampler_rows_no_wrap
#print axioms second_alpha_capacity_no_wrap
end AspisRefine.Relation
