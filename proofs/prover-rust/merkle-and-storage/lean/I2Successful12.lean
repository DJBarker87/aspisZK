import RegistrySuccessful12
import PathClosure9
import ScalarClosure12
import CarryClosure12
import ValueClosure12
import OccupancyClosure12
import AppendClosure12
namespace I2
open Aeneas Aeneas.Std Result ProverAspis
open aspis_statement.pool_v1.pair_forest_trace aspis_statement.pool_v1.pair_trace

/-- Same constructor-success domain authorized for Registry. Allocation failure
is outside this implication; no universal allocation availability is assumed. -/
theorem i2_target_on_registry_success12
    (reserve : StdVecTryReserveExactContents)
    (registry : alloc.vec.Vec PoolV1PairCopyLinkV1)
    (success : build_pool_v1_pair_forest_copy_registry_v1 = ok (.Ok registry)) : I2Target := by
  exact closures_suffice ⟨registry,success,registry_success_length12 registry success⟩
    carryClosure12 scalarClosure12 (pathClosure9 reserve)
    valueClosure12 occupancyClosure12 appendClosure12

#check @i2_target_on_registry_success12
#print axioms i2_target_on_registry_success12
end I2
