import AspisSemanticPoseidonGroupSlice
set_option autoImplicit false
namespace AspisRefine.Semantic
open Aeneas Aeneas.Std AspisX1
open AspisV8R15.ExactTowerBase

/-- Literal M31 embedding used by both statement kernels. -/
def semBLift (m : aspis_core.field.M31) : aspis_core.field.QM31 :=
  ⟨⟨m,aspis_core.field.M31.ZERO⟩,aspis_core.field.CM31.ZERO⟩

theorem semB_lift (m : aspis_core.field.M31) (cm : CanonM31 m) :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m=.ok (semBLift m) ∧
    aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31 m=.ok (semBLift m) ∧
    CanonQM31 (semBLift m) ∧ absQM31 (semBLift m)=(m.val : QM31Exact) := by
  refine ⟨?_,?_,⟨⟨cm,m31_zero_canon⟩,cm31_zero_canon⟩,?_⟩
  · simp [aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31,aspis_core.field.CM31.from_m31,aspis_core.field.QM31.from_cm31,semBLift]
  · simp [aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31,aspis_core.field.CM31.from_m31,aspis_core.field.QM31.from_cm31,semBLift]
  · ext <;> simp [semBLift,absQM31,absCM31,absM31,aspis_core.field.CM31.ZERO,aspis_core.field.M31.ZERO]

#print axioms semB_lift
end AspisRefine.Semantic
