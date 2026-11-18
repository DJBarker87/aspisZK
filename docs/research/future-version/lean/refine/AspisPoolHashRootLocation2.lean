import AspisPoolHashDigestEncoding2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash2
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP
open AspisRefine.BorrowFix12 AspisRefine.PoolHash1
open aspis_statement.pool_v1.root_history

 theorem root_capacity : POOL_V1_ROOT_HISTORY_CAPACITY = .ok (256#usize) := by
  unfold POOL_V1_ROOT_HISTORY_CAPACITY POOL_V1_ROOT_HISTORY_CAPACITY_LOG2
  apply UScalar.shl_equiv
  scalar_tac

 theorem root_location_success : RootLocationGoal12 := by
  intro sequence
  apply spec_result
  unfold root_history_location
  rw [root_capacity]
  step*
  all_goals scalar_tac

#print axioms root_capacity
#print axioms root_location_success
end AspisRefine.PoolHash2
end
