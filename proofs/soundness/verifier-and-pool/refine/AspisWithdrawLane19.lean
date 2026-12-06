import AspisWithdrawCheckpoint19
import AspisPoolHashEntry3
import AspisWithdrawEncodingGoals18

set_option autoImplicit false
noncomputable section
namespace AspisRefine.BorrowFix19
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12
open AspisRefine.BorrowFix13 AspisRefine.BorrowFix14 AspisRefine.BorrowFix18
attribute [local instance] Classical.propDecidable

open AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_accounts
open aspis_statement.pool_v1.incremental_merkle

/-- New plain computation target for the invariant parser's frontier loop.
Its arguments are bytes, integers and field arrays; there is no SDK input. -/
def InvariantFrontierGoal19 : Prop :=
  ∀ (tree : Tree12) (empty : EmptyRoots12),
    empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty →
    CanonicalNodes12 tree.frontier → FrontierShape12 tree.next_leaf_index tree.frontier empty →
    pair_forest.decode_lane_bytes_from_program_invariant_v1_loop
      (Array.to_slice (treeImage3 tree)) tree.next_leaf_index
      (Array.repeat 20#usize (Array.repeat 8#usize aspis_core.field.M31.ZERO)) 0#u8 0#usize =
      .ok (tree.frontier,0#u8)

/-- All byte/header facts reuse the POOL-HASH symbolic image theorems.
Only the different invariant frontier loop remains a named Closed target. -/
theorem invariant_lane_image19 (target : InvariantFrontierGoal19)
    (fixed : Fixed10) (master : solana_pubkey.Pubkey)
    (masterBytes : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes) (laneRange : laneId.val < 8)
    (indexPositive : 0 < tree.next_leaf_index.val) (indexRange : tree.next_leaf_index.val ≤ 1048576)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes) :
    pair_forest.decode_lane_bytes_from_program_invariant_v1
      (Array.to_slice (laneBytes3 masterBytes laneId bump tree)) master laneId bump =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩) := by
  change masterBytes.val ≠ List.replicate 32 (0#u8) at nonzero
  have row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe := fixed.2.2.2.2.1
  obtain ⟨magic,version,lane,count,depth,format,masterRead,reserved,bumpRead,treeRead⟩ :=
    lane_parts3 masterBytes laneId bump tree
  obtain ⟨treeMagic,treeVersion,treeDepth,hash,encoding,index,root⟩ := tree_parts3 tree
  have loopOk := target tree empty emptyOk nodes shape
  have zero : ¬tree.next_leaf_index = 0#u64 := by scalar_tac
  unfold pair_forest.decode_lane_bytes_from_program_invariant_v1
  simp only [array_len12,lane_size12,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false]
  simp only [magic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    version,POOL_V1_PAIR_FOREST_LANE_VERSION,bne_self_eq_false]
  unfold POOL_V1_PAIR_FOREST_LANE_COUNT aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_DEPTH
  simp only [lane,lift,bind_ok,lane_id_guard3 laneId laneRange,ite_false,
    count,cast8_3,depth,cast20_3,bne_self_eq_false,Bool.false_eq_true]
  simp only [format,binding_success3,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    reserved,zero_byte_scan3,masterRead,copy_array_slice10,core.result.Result.unwrap,
    nonzero_compare3 masterBytes nonzero,keyBytes,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,
    decide_true,bind_ok,
    bumpRead,bne_self_eq_false,lift,bind_ok]
  unfold POOL_V1_PAIR_FOREST_LANE_HEADER_BYTES
  simp only [treeRead,treeMagic,compare_self3 row,bind_ok,Bool.false_eq_true,ite_false,
    treeVersion,POOL_V1_TREE_STATE_VERSION,treeDepth,cast20_3,bne_self_eq_false,
    hash,aspis_statement.pool_v1.format.POOL_V1_TREE_HASH_VERSION,
    encoding,aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,lift,bind_ok]
  simp only [index,copy_array_slice10,core.result.Result.unwrap,u64_bytes_roundtrip,lift,bind_ok,
    pair_capacity_value3,lane_index_guard3 tree indexRange,ite_false,root,shared_array_slice2,
    decode_encoded2 tree.root canonical,loopOk,zero,bumpRead]
  all_goals simp [-List.reduceReplicate,reserved,page_zero3,nonzero_compare3 masterBytes nonzero,
    byte_array_eq3,NonzeroBytes18,Array.repeat_val,nonzero,bind_ok]

/-- Stored-bump lane account boundary. Both borrows reuse exactly one guard
and one old image; no new opaque observation for an Aspis helper is used. -/
theorem terminal_lane_boundary19 (target : InvariantFrontierGoal19) (fixed : Fixed10)
    (pool master : solana_pubkey.Pubkey) (info : solana_account_info.AccountInfo)
    (masterBytes : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : NonzeroBytes18 masterBytes) (laneRange : laneId.val < 8)
    (indexPositive : 0 < tree.next_leaf_index.val) (indexRange : tree.next_leaf_index.val ≤ 1048576)
    (canonical : CanonicalWords11 tree.root) (nodes : CanonicalNodes12 tree.frontier)
    (shape : FrontierShape12 tree.next_leaf_index tree.frontier empty)
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty)
    (owner : info.owner = pool) (writable : info.is_writable = true)
    (signer : info.is_signer = false) (executable : info.executable = false)
    (guard : Guard14) (release : Release14)
    (borrow : solana_account_info.AccountInfo.try_borrow_data info = .ok (.Ok guard,release))
    (read : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard =
      .ok (Array.to_slice (laneBytes3 masterBytes laneId bump tree)))
    (keyBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (pda : solana_pubkey.Pubkey.create_program_address
      (LaneSeeds13 masterBytes laneId bump) pool = .ok (.Ok info.key)) :
    pair_forest.decode_terminal_lane_box_v1 pool master laneId info =
      .ok (.Ok ⟨bump,masterBytes,laneId,tree⟩) := by
  have decoded := invariant_lane_image19 target fixed master masterBytes laneId bump tree empty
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
  simp [pair_forest.decode_terminal_lane_box_v1,pair_forest.decode_lane_account_from_program_invariant_v1,
    history.require_program_account,core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,
    core.cmp.PartialEq.ne.trait_default,owner,writable,signer,executable,eqRow,
    pair_forest.stored_lane_bump,borrow,read,array_len12,lane_size12,bumpRead,
    pair_forest.lane_address_matches,POOL_V1_PAIR_FOREST_LANE_COUNT,rangeNat,asRef,
    registry.stored_bump_address_matches,pda,combinator,optionRow,decoded,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool,
    registry.stored_bump_address_matches.closure.Insts.CoreOpsFunctionFnOnceTuplePubkeyBool.call_once,
    core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,bind_tc_eq]

#print axioms InvariantFrontierGoal19
#print axioms invariant_lane_image19
#print axioms terminal_lane_boundary19
end AspisRefine.BorrowFix19
end
