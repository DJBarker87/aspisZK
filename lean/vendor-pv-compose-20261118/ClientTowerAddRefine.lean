/- Authored proof script port; emitted declarations imported unchanged by reference. -/
import ClientM31Refine

namespace PVQM31
open Aeneas Aeneas.Std ProverAspis

/-- Pinned emitted CM31.add refines the unchanged tower operation. -/
theorem cm31_add_refines (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) :
    ∃ z, aspis_core.field.CM31.add x y = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x + absCM31 y := by
  obtain ⟨a, ha, ca, ea⟩ := m31_add_refines x.a y.a hx.1 hy.1
  obtain ⟨b, hb, cb, eb⟩ := m31_add_refines x.b y.b hx.2 hy.2
  refine ⟨⟨a, b⟩, ?_, ⟨ca, cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.add, ha, hb, bind_ok]
  · ext <;> simp [absCM31, ea, eb]

/-- Pinned emitted CM31.sub refines the unchanged tower operation. -/
theorem cm31_sub_refines (x y : aspis_core.field.CM31)
    (hx : CanonCM31 x) (hy : CanonCM31 y) :
    ∃ z, aspis_core.field.CM31.sub x y = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = absCM31 x - absCM31 y := by
  obtain ⟨a, ha, ca, ea⟩ := m31_sub_refines x.a y.a hx.1 hy.1
  obtain ⟨b, hb, cb, eb⟩ := m31_sub_refines x.b y.b hx.2 hy.2
  refine ⟨⟨a, b⟩, ?_, ⟨ca, cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.sub, ha, hb, bind_ok]
  · ext <;> simp [absCM31, ea, eb]

/-- Pinned emitted CM31.neg refines the unchanged tower operation. -/
theorem cm31_neg_refines (x : aspis_core.field.CM31) (hx : CanonCM31 x) :
    ∃ z, aspis_core.field.CM31.neg x = Result.ok z ∧
      CanonCM31 z ∧ absCM31 z = -absCM31 x := by
  obtain ⟨a, ha, ca, ea⟩ := m31_neg_refines x.a hx.1
  obtain ⟨b, hb, cb, eb⟩ := m31_neg_refines x.b hx.2
  refine ⟨⟨a, b⟩, ?_, ⟨ca, cb⟩, ?_⟩
  · simp only [aspis_core.field.CM31.neg, ha, hb, bind_ok]
  · ext <;> simp [absCM31, ea, eb]

/-- Pinned emitted QM31.add refines the unchanged tower operation. -/
theorem qm31_add_refines (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.add x y = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x + absQM31 y := by
  obtain ⟨a, ha, ca, ea⟩ := cm31_add_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨b, hb, cb, eb⟩ := cm31_add_refines x.c1 y.c1 hx.2 hy.2
  refine ⟨⟨a, b⟩, ?_, ⟨ca, cb⟩, ?_⟩
  · simp only [aspis_core.field.QM31.add, ha, hb, bind_ok]
  · ext <;> simp [absQM31, ea, eb]

/-- Pinned emitted QM31.sub refines the unchanged tower operation. -/
theorem qm31_sub_refines (x y : aspis_core.field.QM31)
    (hx : CanonQM31 x) (hy : CanonQM31 y) :
    ∃ z, aspis_core.field.QM31.sub x y = Result.ok z ∧
      CanonQM31 z ∧ absQM31 z = absQM31 x - absQM31 y := by
  obtain ⟨a, ha, ca, ea⟩ := cm31_sub_refines x.c0 y.c0 hx.1 hy.1
  obtain ⟨b, hb, cb, eb⟩ := cm31_sub_refines x.c1 y.c1 hx.2 hy.2
  refine ⟨⟨a, b⟩, ?_, ⟨ca, cb⟩, ?_⟩
  · simp only [aspis_core.field.QM31.sub, ha, hb, bind_ok]
  · ext <;> simp [absQM31, ea, eb]

#print axioms cm31_add_refines
#print axioms cm31_sub_refines
#print axioms cm31_neg_refines
#print axioms qm31_add_refines
#print axioms qm31_sub_refines
end PVQM31
