import I3StdMapPointwise
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31
set_option backward.isDefEq.respectTransparency false

theorem map_pointwise_add_sum (row : StdArrayMapPointwise19) : StdArrayMapAddSum19 := by
  intro input sum output success i
  exact row _ input sum (fun a => aspis_core.field.QM31.add a sum) (by intro a; rfl) output success i

theorem map_pointwise_prepare_three (row : StdArrayMapPointwise19) : StdArrayMapPrepareThree19 := by
  intro input output success i
  exact row _ input aspis_core.field.PreparedQm31Multiplier.new aspis_core.field.PreparedQm31Multiplier.new
    (by intro a; rfl) output success i

theorem map_pointwise_extension_limbs (row : StdArrayMapPointwise19) : StdArrayMapExtensionLimbs19 := by
  intro input output success i l
  have h := row _ input aspis_statement.state_only_poseidon.extension_limbs
    aspis_statement.state_only_poseidon.extension_limbs (by intro a; rfl) output success i
  unfold aspis_statement.state_only_poseidon.extension_limbs at h
  have he := Result.ok_injective h
  rw [←he]
  fin_cases l <;> rfl

#print axioms map_pointwise_add_sum
#print axioms map_pointwise_prepare_three
#print axioms map_pointwise_extension_limbs
end I3
