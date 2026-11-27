import AspisM31InverseRefine

namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Montgomery's backwards invariant. This is an algebra lemma, not a
statement that an arbitrary execution built the required prefixes. -/
theorem geometry_montgomery_identity {F : Type} [Field F] (p x : F)
    (hp : p ≠ 0) (hx : x ≠ 0) :
    (p*x)⁻¹*p = x⁻¹ ∧ (p*x)⁻¹*x = p⁻¹ := by
  constructor <;> field_simp <;> ring

/-- One actual emitted multiplication/inversion/backwards step. The
nonzero requirements are precisely the batch-inversion partial domain. -/
theorem geometry_batch_step (p x : aspis_core.field.M31)
    (cp : CanonM31 p) (cx : CanonM31 x)
    (hp : absM31 p ≠ 0) (hx : absM31 x ≠ 0) :
    ∃ product inv out prev,
      aspis_core.field.M31.mul p x = Result.ok product ∧
      aspis_core.field.M31.inv product = Result.ok inv ∧
      aspis_core.field.M31.mul inv p = Result.ok out ∧
      aspis_core.field.M31.mul inv x = Result.ok prev ∧
      CanonM31 out ∧ CanonM31 prev ∧
      absM31 out = (absM31 x)⁻¹ ∧ absM31 prev = (absM31 p)⁻¹ := by
  obtain ⟨product, he, ce, ee⟩ := m31_mul_refines p x cp cx
  have hn : absM31 product ≠ 0 := by rw [ee]; exact mul_ne_zero hp hx
  obtain ⟨inv, hi, ci, ei⟩ := m31_inv_refines product ce hn
  obtain ⟨out, ho, co, eo⟩ := m31_mul_refines inv p ci cp
  obtain ⟨prev, hv, cv, ev⟩ := m31_mul_refines inv x ci cx
  refine ⟨product, inv, out, prev, he, hi, ho, hv, co, cv, ?_, ?_⟩
  · rw [eo, ei, ee]; exact (geometry_montgomery_identity _ _ hp hx).1
  · rw [ev, ei, ee]; exact (geometry_montgomery_identity _ _ hp hx).2

#print axioms geometry_montgomery_identity
#print axioms geometry_batch_step
end AspisRefine
