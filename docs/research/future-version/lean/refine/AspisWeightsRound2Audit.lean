import AspisWeightsOptimizedMle
import AspisWeightsScalarRefine

/-! Focused round-2 closure audit, not a frozen release manifest replay. -/
#print axioms AspisWeightsModel.literal_read_withRows_eq_self
#print axioms AspisWeightsModel.literal_read_relW_eq_relWMle
#print axioms AspisWeightsInactive.table
#print axioms AspisWeightsInactive.selected_columns_eq_groups
#print axioms AspisWeightsInactive.selected_inactive_tensor_eq_groups
#print axioms AspisWeightsLibra.libraBlock_eq_factored
#print axioms AspisWeightsLibra.libraAt_eq_factoredAt
#print axioms AspisWeightsModel.literal_read_relW_eq_optimized
#print axioms AspisRefine.weights_scalar_factor_unroll
#print axioms AspisRefine.weights_scalar_factor_refines
#print axioms AspisRefine.weights_scalar_value_at_powers
