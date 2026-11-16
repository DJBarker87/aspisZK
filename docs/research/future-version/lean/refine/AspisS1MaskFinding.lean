import AspisAbsField

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Concrete u64 witness for the false mask bound in S1 verifier:251.
The mask and cast are exactly the ones used by the pinned emitted reduction. -/
theorem s1_verifier_251_emitted_mask_value :
    ((2147483647#u64) &&& (UScalar.cast .U64 aspis_core.field.P)).val =
      AspisV8R15.ExactTowerBase.P := by
  unfold aspis_core.field.P AspisV8R15.ExactTowerBase.P
  decide

/-- The intermediate bounding assertion in S1 verifier:251 is false even for
an emitted u64 input. This says nothing adverse about the final reduction. -/
theorem s1_verifier_251_emitted_bound_false :
    ¬ (((2147483647#u64) &&& (UScalar.cast .U64 aspis_core.field.P)).val ≤ 2^31 - 2) := by
  rw [s1_verifier_251_emitted_mask_value]
  decide

#print axioms s1_verifier_251_emitted_mask_value
#print axioms s1_verifier_251_emitted_bound_false
end AspisRefine
