import I3MapInternalSpecialization
import I3MapValueSpecialization
import I3EmptyRootEquality
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem map_pointwise_identity_m31 (row : StdArrayMapPointwise19) : I2.StdArrayMapIdentityM31 := by
  intro input output success
  unfold aspis_statement.pool_v1.pair_forest_copy_builder.digest at success
  have eq : output=input := by
    apply array_eq_of_reads
    intro i
    have h := row _ input aspis_core.field.M31.constructor aspis_core.field.M31.constructor
      (by intro a; rfl) output success i
    exact (Result.ok_injective h).symm
  exact congrArg Array.val eq

#print axioms map_pointwise_identity_m31
end I3
