import AspisWithdrawLane19
import AspisPoolHashInvariantFrontier4

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix67
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19
open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
attribute [local instance] Classical.propDecidable

theorem checkpoint_lane_boundary67 (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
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
      (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key)) :
    pair_forest.decode_lane_account_from_program_invariant_v1 pool master laneId info false =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩) := by
  have decoded := invariant_lane_image19 AspisRefine.PoolHash4.invariant_frontier4 fixed master masterBytes laneId bump tree empty
    nonzero laneRange indexPositive indexRange canonical nodes shape emptyOk keyBytes
  have bumpRead := (lane_parts3 masterBytes laneId bump tree).2.2.2.2.2.2.2.2.1
  have eqRow := fixed.1
  have asRef := fixed.2.2.2.2.2.2.2.2.1 master masterBytes keyBytes
  have combinator := fixed.2.2.2.2.2.1
  have optionRow := fixed.2.2.2.2.2.2.2.1.1
  unfold AspisContracts.SdkTypeModels.poolPubkeyEq at eqRow
  unfold AspisContracts.CoreOptionResultCombinators.poolIsOkAnd at combinator
  have rangeNat : ¬8 ≤ laneId.val := by omega
  simp only [LaneSeeds13] at pda
  simp [pair_forest.decode_lane_account_from_program_invariant_v1,
    history.require_program_account,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    core.cmp.PartialEq.ne.trait_default,owner,writable,signer,executable,eqRow,
    pair_forest.stored_lane_bump,borrow,read,array_len12,lane_size12,bumpRead,
    pair_forest.lane_address_matches,POOL_V1_PAIR_FOREST_LANE_COUNT,rangeNat,asRef,
    registry.stored_bump_address_matches,pda,combinator,optionRow,decoded,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms checkpoint_lane_boundary67
end AspisRefine.BorrowFix67
end
