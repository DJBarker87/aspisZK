import I3SchedulePacked
import I3PathPacked
import I3ValuePackedReadback
import I3ValuePackedDegree
import I3OccupancyPacked
noncomputable section
namespace I3
open Aeneas Aeneas.Std Result ProverAspis PVQM31 Polynomial
open AspisV8R15.ExactTowerBase

def semanticFourPrefixPolynomial (fee : Polynomial QM31Exact) (variant : SemanticVariant) (high low z succ xor : Nat → Polynomial QM31Exact) :=
  occupancyPackedPolynomial variant high low z
    (valuePackedPolynomial fee high low z succ xor
      (pathPackedPolynomial high low z succ
        (schedulePackedPolynomial variant high low z (fun _ => 0))))

/-- The first four source calls in `semantic_packed`, with its actual zero initialization. -/
def nativeSemanticFourPrefix
    (sp : aspis_statement.pool_v1.pair_forest_semantic_terminal.SemanticPublic)
    (openings : aspis_statement.state_only_poseidon.StateOnlyPoseidonOpenings)
    (selectors : aspis_statement.pool_v1.pair_forest_copy_terminal.Selectors) := do
  let p1 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_schedule_lanes
    (Array.repeat 24#usize aspis_core.field.QM31.ZERO) sp openings selectors
  let p2 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_path_lanes p1 openings selectors
  let p3 ← aspis_statement.pool_v1.pair_forest_semantic_terminal.add_value_lanes sp.fee_amount p2 openings selectors
  aspis_statement.pool_v1.pair_forest_semantic_terminal.add_occupancy_lanes p3 sp openings selectors

#print axioms nativeSemanticFourPrefix
end I3
