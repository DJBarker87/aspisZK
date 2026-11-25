import RegistryForestModel10
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem forest_finite_sparse10 :
    finiteCounterSafe10 (·.producer_row) forestModelRows10 ∧
    finiteCounterSafe10 (·.consumer_row) forestModelRows10 := by
  unfold finiteCounterSafe10
  decide

theorem forest_row_bounds10 :
    ∀ x ∈ forestModelRows10, x.producer_row.val < 1024 ∧ x.consumer_row.val < 1024 := by
  decide

theorem forest_endpoint_safe10 : EndpointSafe10 forestModelRows10 := by
  refine ⟨forest_row_bounds10,?_⟩
  intro r
  exact ⟨count_any_row10 _ _ forest_finite_sparse10.1 r,
    count_any_row10 _ _ forest_finite_sparse10.2 r⟩

#print axioms forest_finite_sparse10
#print axioms forest_row_bounds10
#print axioms forest_endpoint_safe10
end I2
