import I3CompleteOracleModel
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31

theorem qm31_inhabited_coherent :
    I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence=qm31InhabitedI3 := by
  unfold I3SumProducts.instInhabitedRustQM31_i3SumProductsFullCorrespondence qm31InhabitedI3
  unfold aspis_core.field.QM31.ZERO
  rfl

#print axioms qm31_inhabited_coherent
end I3
