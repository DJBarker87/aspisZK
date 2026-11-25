import I3MapIdentitySpecialization
import I3MapPointwiseModel
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

theorem map_pointwise_owner_batch (platform : I1.PlatformWord64) (row : StdArrayMapPointwise19) :
    StdArrayMapExtensionLimbs19 ∧ StdArrayMapAddSum19 ∧ StdArrayMapInternal19 ∧
      StdArrayMapPrepareThree19 ∧ StdArrayMapValueSelectors19 ∧ I2.StdArrayMapIdentityM31 :=
  ⟨map_pointwise_extension_limbs row,map_pointwise_add_sum row,map_pointwise_internal platform row,
    map_pointwise_prepare_three row,map_pointwise_value_selectors platform row,map_pointwise_identity_m31 row⟩

#print axioms map_pointwise_owner_batch
end I3
