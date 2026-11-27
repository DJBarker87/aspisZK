import I3SelectorRow
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase
set_option backward.isDefEq.respectTransparency false

def nativeLiftM31 (m : aspis_core.field.M31) : aspis_core.field.QM31 :=
  ⟨⟨m,aspis_core.field.M31.ZERO⟩,⟨aspis_core.field.M31.ZERO,aspis_core.field.M31.ZERO⟩⟩

theorem nativeLiftM31_canonical (m : aspis_core.field.M31) (hm : CanonM31 m) :
    CanonQM31 (nativeLiftM31 m) := ⟨⟨hm,m31_zero_canon⟩,⟨m31_zero_canon,m31_zero_canon⟩⟩

theorem nativeLiftM31_decode (m : aspis_core.field.M31) :
    absQM31 (nativeLiftM31 m)=baseToQ (absM31 m) := by
  ext <;> simp [nativeLiftM31,absQM31,absCM31,baseToQ,absM31_zero]

theorem copy_lift_m31 (m : aspis_core.field.M31) :
    aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31 m=ok (nativeLiftM31 m) := by
  simp [aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31,aspis_core.field.CM31.from_m31,
    aspis_core.field.QM31.from_cm31,aspis_core.field.CM31.ZERO,aspis_core.field.M31.ZERO,nativeLiftM31]

theorem semantic_lift_m31 (m : aspis_core.field.M31) :
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31 m=ok (nativeLiftM31 m) := by
  simpa only [aspis_statement.pool_v1.pair_forest_copy_terminal.lift_m31,
    aspis_statement.pool_v1.pair_forest_semantic_terminal.lift_m31] using copy_lift_m31 m

#print axioms nativeLiftM31_canonical
#print axioms nativeLiftM31_decode
#print axioms copy_lift_m31
#print axioms semantic_lift_m31
end I3
