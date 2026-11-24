import AspisCheckpointLane67
import AspisCheckpointPush68

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix70
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.BorrowFix67 AspisRefine.BorrowFix68
open aspis_statement.pool_v1.pair_forest_accounts

def branch70 (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (laneId : U8) (v : alloc.vec.Vec PoolV1PairForestLaneStateV1) :
    Result (core.result.Result (alloc.vec.Vec PoolV1PairForestLaneStateV1) solana_program_error.ProgramError) := do
  let ai ← Slice.index_usize accounts i
  let r ← pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId ai false
  match r with
  | .Ok state => do
    let out ← alloc.vec.Vec.push v state
    .ok (.Ok out)
  | .Err err => .ok (.Err err)

theorem checkpoint_branch70 (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (info : solana_account_info.AccountInfo)
    (v : alloc.vec.Vec PoolV1PairForestLaneStateV1)
    (masterBytes : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes) (laneRange : laneId.val < 8)
    (indexPositive : 0 < tree.next_leaf_index.val) (indexRange : tree.next_leaf_index.val ≤ 1048576)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (owner : info.owner = pool) (writable : info.is_writable = false)
    (signer : info.is_signer = false) (executable : info.executable = false)
    (guard : Guard14) (release : Release14)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
      .ok (Array.to_slice (laneBytes3 masterBytes laneId bump tree)))
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (pda : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key))
    (get : Slice.index_usize accounts i = .ok info) (bound : v.val.length < Usize.max) :
    branch70 pool master accounts i laneId v ⦃ fun r =>
      ∃ out, r = .Ok out ∧ out.val = v.val ++ [⟨bump,masterBytes,laneId,tree⟩] ∧
        out.val.length = v.val.length + 1 ⦄ := by
  have dec := checkpoint_lane_boundary67 fixed pool master info masterBytes laneId bump tree empty
    nonzero laneRange indexPositive indexRange canonical nodes shape emptyOk owner writable signer executable
    guard release borrow read keyBytes pda
  unfold branch70
  rw [get, bind_ok, dec, bind_ok]
  have hp := checkpoint_push68 v ⟨bump,masterBytes,laneId,tree⟩ bound
  step
  exact ⟨r, rfl, r_post, r_post1⟩

#print axioms checkpoint_branch70
end AspisRefine.BorrowFix70
end
