import AspisM31SmallDotRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1

/-- Exact rejection on the unequal-length part of the emitted slice domain. -/
theorem qm31_m31_dot_length_mismatch (weights : Slice aspis_core.field.QM31)
    (values : Slice aspis_core.field.M31) (h : weights.val.length ≠ values.val.length) :
    aspis_core.field.qm31_m31_dot weights values = Result.fail .assertionFailure := by
  have hl : Slice.len weights ≠ Slice.len values := by
    intro he
    apply h
    have hv := congrArg UScalar.val he
    simpa [Slice.len] using hv
  simp [aspis_core.field.qm31_m31_dot,massert,hl]

#print axioms qm31_m31_dot_length_mismatch
end AspisRefine
