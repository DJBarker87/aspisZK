import AspisWeightsModelFinding
import AspisWeightsEmbeddedMle

/-! Focused combined import and axioms audit of this lane's model checkpoint.
This is not a frozen release manifest replay or an emitted-code refinement. -/
#print axioms AspisWeightsModel.no_functional_independent_answer
#print axioms AspisWeightsTensor.fold_eq_functional_probe
#print axioms AspisWeightsSelected.fold_selected_eq_parts
#print axioms AspisWeightsFactors.five_factor_model
#print axioms AspisWeightsFactors.fold_point_eq_pointMle
#print axioms AspisWeightsFactors.fold_circle_eq_circleMle
#print axioms AspisWeightsComponents.rowPart_eq_inactiveTensor
#print axioms AspisWeightsComponents.fold_libra_eq_libraAt
#print axioms AspisWeightsModel.relW_selected_embed_eq_relWMle
