import AspisDepositRows14
import AspisPoolHashRequestFinding2

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix14
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12

/-- The exact request instance consumed by this execution. This reuses the
POOL-HASH corrected domain; the false universal RequestCodecGoal12 is absent. -/
theorem request_one14 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ∃ bytes request, RequestBytes12 ZeroDigest11 ZeroDigest11 (1#u32) = .ok bytes ∧ bytes.val.length = 80 ∧
      pair_forest.decode_pair_forest_deposit_instruction_v1 bytes = .ok (.Ok request) ∧
      request.owner_key = ZeroDigest11 ∧ request.salt = ZeroDigest11 ∧ request.amount = 1#u32 :=
  AspisRefine.PoolHash2.request_corrected_success2 row ZeroDigest11 ZeroDigest11 (1#u32)
    zero_canonical11 zero_canonical11 (by decide) (by decide)

/-- Reuse the compiled counterexample. It concerns the old universal target,
not the one-unit request used by the common execution. -/
theorem old_request_target_false14 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) :
    ¬ RequestCodecGoal12 := AspisRefine.PoolHash2.request_goal_false2 row

#print axioms request_one14
#print axioms old_request_target_false14
end AspisRefine.BorrowFix14
end
