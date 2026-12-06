import AspisCM31MulRefine

/-! Exact small source helpers. No constant table is reduced here. -/
namespace AspisRefine
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

theorem geometry_table_value (a b : U32) :
    aspis_r1_cost_probe.fast_domain.table_value (a,b) =
      Result.ok ({ a, b } : aspis_core.field.CM31) := by
  simp only [aspis_r1_cost_probe.fast_domain.table_value, aspis_core.field.CM31.new]
  rfl

theorem geometry_table_value_abstraction (a b : U32) :
    absCM31 ({ a, b } : aspis_core.field.CM31) =
      (⟨(a.val : M31Exact), (b.val : M31Exact)⟩ : CM31Exact) := rfl

/-- The arithmetic performed by line_node, before its table-input bridge.
Canonicality is the named field-refinement domain. -/
theorem geometry_line_arithmetic (x : aspis_core.field.M31) (hx : CanonM31 x) :
    ∃ z, (do
      let s ← aspis_core.field.M31.mul x x
      let d ← aspis_core.field.M31.double s
      aspis_core.field.M31.sub d aspis_core.field.M31.ONE) = Result.ok z ∧
      CanonM31 z ∧ absM31 z = 2 * absM31 x ^ 2 - 1 := by
  obtain ⟨s, hs, cs, es⟩ := m31_mul_refines x x hx hx
  obtain ⟨d, hd, cd, ed⟩ := m31_double_refines s cs
  obtain ⟨z, hz, cz, ez⟩ := m31_sub_refines d _ cd m31_one_canon
  refine ⟨z, ?_, cz, ?_⟩
  · simp only [hs, hd, hz, bind_ok]
  · rw [ez, ed, es, absM31_one]; ring

#print axioms geometry_table_value
#print axioms geometry_table_value_abstraction
#print axioms geometry_line_arithmetic
end AspisRefine
