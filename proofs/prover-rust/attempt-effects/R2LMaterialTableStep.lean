import R2LMaterialPaddingFrom

noncomputable section
open Aeneas Aeneas.Std Result ProverAspis
namespace PTOP.R2L.Material
set_option autoImplicit false

/-- Only an included inactive row reads the table. Thus short-slice behaviour
is preserved even on malformed inputs; no eager-read transport is assumed. -/
def tableStep {A : Type} (add : A → A → Result A) (sum : A) (active : Bool)
    (row dependent : Usize) (values : Slice A) : Result A :=
  if active then ok sum else
  if row != dependent then do
    let value ← Slice.index_usize values row
    add sum value
  else ok sum

theorem material_inactive_step (sum : aspis_core.field.QM31) (active : Bool)
    (row dependent : Usize) (values : Slice aspis_core.field.QM31) :
    aspis_prover.state_only_hiding.inactive_qm31_sum_except_step sum active row dependent values =
      tableStep aspis_core.field.QM31.add sum active row dependent values := by
  unfold aspis_prover.state_only_hiding.inactive_qm31_sum_except_step tableStep
  rfl

#print axioms material_inactive_step
end PTOP.R2L.Material
end
