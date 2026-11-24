import AspisCheckpointBranch70

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix71
open Aeneas Aeneas.Std AspisX2 AspisRefine.BorrowFix70
open aspis_statement.pool_v1.pair_forest_accounts

/-- Factoring a branch out of its continuation, without unfolding lane decoding. -/
theorem checkpoint_continue71 {T : Type}
    (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (laneId : U8) (v : alloc.vec.Vec PoolV1PairForestLaneStateV1)
    (k : alloc.vec.Vec PoolV1PairForestLaneStateV1 → Result (core.result.Result T solana_program_error.ProgramError)) :
    (do
      let r ← branch70 pool master accounts i laneId v
      match r with
      | .Ok out => k out
      | .Err err => .ok (.Err err)) =
    (do
      let ai ← Slice.index_usize accounts i
      let r ← pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId ai false
      match r with
      | .Ok state => do
        let out ← alloc.vec.Vec.push v state
        k out
      | .Err err => .ok (.Err err)) := by
  unfold branch70
  simp only [bind_tc_eq, Aeneas.Std.bind_assoc]
  congr 1
  funext ai
  congr 1
  funext r
  cases r <;> simp [bind_tc_eq, Aeneas.Std.bind_assoc]

#print axioms checkpoint_continue71
end AspisRefine.BorrowFix71
end
