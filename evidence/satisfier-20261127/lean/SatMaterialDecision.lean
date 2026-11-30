import SatPoleMaterial
import SatSelectorBounded

noncomputable section
namespace PTOP.Satisfier.NativePole
open I3 PVSim.Causal PTOP.EarlyRows PTOP.Satisfier.Payment
open PTOP.Satisfier PTOP.ComposeArithmetic22P PTOP.ComposeArithmetic23P
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

/-- Complete all-material failure family under the explicit native std law.
This contract is an argument, not an added axiom or a discharged premise. -/
theorem material_cube_false_from_trailing (trailing : StdU16TrailingZerosAdopted16Nov) :
    ∃ i : Fin 29,
      let z := poleColumns (i.val : F)
      row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 ≠
        cube 10 (oracle23 Native.g rep terminal z) := by
  apply material_cube_false_if_active
  rw [active44_from_trailing trailing]
  exact one_ne_zero

theorem not_material_cube_from_trailing (trailing : StdU16TrailingZerosAdopted16Nov) :
    ¬ MaterialCube := by
  apply not_material_cube_if_active
  rw [active44_from_trailing trailing]
  exact one_ne_zero

/-- An unconditional statement of the exact conflict: the requested all-material
premise and the native trailing-zero semantic contract cannot both hold. -/
theorem material_cube_incompatible_with_trailing :
    ¬ (MaterialCube ∧ StdU16TrailingZerosAdopted16Nov) := by
  rintro ⟨hc,ht⟩
  exact not_material_cube_from_trailing ht hc

/-- Proposed correction, stated only: require clearance at each material's
lambda and chi. No proof of this proposition is claimed in this module. -/
def ClearMaterialCube : Prop := ∀ mat : Material4,
  let z := arithmeticColumns23 Native.pivot Native.g base paymentLayout words tower rep
    pre 0 .privateTransfer (restrictMaterial21 mat)
  helperClear23 pre 0 .privateTransfer (rep z.2.lambda) (rep z.2.chi) →
    row14 Native.g.w (PTOP.LateRowsPivot.extraCoefficients Native.g.order Native.g.first) z.1 =
      cube 10 (oracle23 Native.g rep terminal z)

#print axioms material_cube_false_from_trailing
#print axioms not_material_cube_from_trailing
#print axioms material_cube_incompatible_with_trailing
#check ClearMaterialCube
end PTOP.Satisfier.NativePole
end
