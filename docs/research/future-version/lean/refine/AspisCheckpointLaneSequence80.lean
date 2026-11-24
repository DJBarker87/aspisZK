import AspisCheckpointMasterBoundary76
import AspisCheckpointPlanValue60
import AspisPoolHashLaneEncode3

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix80
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix12 AspisRefine.PoolHash59

theorem checkpoint_lane_sequence80
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (expected : Usize) (pool : Array U8 32#usize)
    (master : lane.master = pool)
    (order : core.convert.num.FromUsizeU8.from lane.lane_id = expected)
    (bound : lane.tree.next_leaf_index ≤ 1048576#u64) :
    aspis_statement.pool_v1.pair_forest_accounts.checkpoint_lane_sequence_v1 lane expected pool =
      .ok (.Ok lane.tree.next_leaf_index) := by
  subst pool
  have notHigh : ¬ lane.tree.next_leaf_index > 1048576#u64 := by scalar_tac
  simp [aspis_statement.pool_v1.pair_forest_accounts.checkpoint_lane_sequence_v1,
    core.array.equality.PartialEqArray.ne, core.array.equality.PartialEqArray.eq,
    core.slice.cmp.PartialEqSlice.eq, byte_zip_self12, order,
    AspisRefine.PoolHash3.pair_capacity_value3, notHigh,
    lift, bind_tc_eq]
  scalar_tac

#print axioms checkpoint_lane_sequence80
end AspisRefine.BorrowFix80
end
