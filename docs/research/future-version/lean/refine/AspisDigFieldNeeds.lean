import AspisAbsField

/-! Exact field-operation obligations for the remaining circle proof.
These are Prop definitions for the expressly permitted P0-ABS merge handoff,
not axioms and not assumed sampler-correctness results. No round-3 division
or gamma arithmetic theorem depends on them. -/
set_option autoImplicit false
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
abbrev CircleK := aspis_core.field.QM31

def FieldFact_QM31_mul : Prop :=
  ∀ x y : CircleK, CanonQM31 x → CanonQM31 y →
    ∃ z, aspis_core.field.QM31.mul x y = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x * absQM31 y

def FieldFact_QM31_square : Prop :=
  ∀ x : CircleK, CanonQM31 x →
    ∃ z, aspis_core.field.QM31.square x = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x ^ 2

def FieldFact_QM31_add : Prop :=
  ∀ x y : CircleK, CanonQM31 x → CanonQM31 y →
    ∃ z, aspis_core.field.QM31.add x y = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x + absQM31 y

def FieldFact_QM31_sub : Prop :=
  ∀ x y : CircleK, CanonQM31 x → CanonQM31 y →
    ∃ z, aspis_core.field.QM31.sub x y = .ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x - absQM31 y

/-- Includes the zero case, rather than presupposing inverse totality. -/
def FieldFact_QM31_try_inv : Prop :=
  ∀ x : CircleK, CanonQM31 x →
    (absQM31 x = 0 → aspis_core.field.QM31.try_inv x = .ok none) ∧
    (absQM31 x ≠ 0 → ∃ z, aspis_core.field.QM31.try_inv x = .ok (some z) ∧
      CanonQM31 z ∧ absQM31 z = (absQM31 x)⁻¹)
end AspisRefine
