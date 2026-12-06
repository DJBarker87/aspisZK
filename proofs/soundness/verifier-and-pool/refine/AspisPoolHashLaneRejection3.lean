import AspisPoolHashBadAppend3
import AspisPoolHashLaneEncode3

/-! Error-continuation propagation through the tree and lane encoders. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash3
open Aeneas Aeneas.Std AspisX2
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.PoolHash1 AspisRefine.PoolHash2
open aspis_statement.pool_v1.incremental_merkle aspis_statement.pool_v1.pair_forest_accounts

theorem tree_encode_error3 (tree : Tree12) (empty : EmptyRoots12) (err : PoolV1TreeError)
    (rejected : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Err err)) :
    IncrementalMerkleTreeV1.encode_with_empty_roots tree empty = .ok (.Err err) := by
  unfold IncrementalMerkleTreeV1.encode_with_empty_roots
  rw [rejected]
  simp only [bind_tc_eq,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]

theorem lane_encode_error3 (master : Array U8 32#usize) (laneId bump : U8) (tree : Tree12) (empty : EmptyRoots12)
    (nonzero : master.val ≠ List.replicate 32 (0#u8)) (laneRange : laneId.val < 8)
    (indexRange : tree.next_leaf_index.val ≤ 2^20) (err : PoolV1TreeError)
    (rejected : IncrementalMerkleTreeV1.validate_with_empty_roots tree empty = .ok (.Err err)) :
    encode_pool_v1_pair_forest_lane_state_v1 ⟨bump,master,laneId,tree⟩ empty = .ok (.Err (.Tree err)) := by
  unfold encode_pool_v1_pair_forest_lane_state_v1 POOL_V1_PAIR_FOREST_LANE_COUNT
  simp only [bind_tc_eq,lift,bind_ok,lane_id_guard3 laneId laneRange,ite_false,nonzero_compare3 master nonzero,
    Bool.false_eq_true,pair_capacity_value3,lane_index_guard3 tree indexRange,
    tree_encode_error3 tree empty err rejected,core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    PoolV1PairForestAccountErrorV1.Insts.CoreConvertFromPoolV1TreeError,
    PoolV1PairForestAccountErrorV1.Insts.CoreConvertFromPoolV1TreeError.from]

theorem lane_encoding_false_of_cells3 (row : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (h : Nat → Digest12) (bad : Digest12) (canonical : ∀ i < 20, CanonicalWords11 (h i))
    (cells : ∀ i < 20, aspis_statement.pool_v1.format.pool_v1_tree_parent (h i) (h i) = .ok (h (i+1)))
    (mixed : aspis_statement.pool_v1.format.pool_v1_tree_parent (h 19) (h 0) = .ok bad)
    (different : h 20 ≠ bad) : ¬LaneEncodingGoal12 := by
  intro goal
  let master : Array U8 32#usize := Array.make 32#usize ((1#u8)::List.replicate 31 (0#u8)) (by simp)
  have nonzero : master.val ≠ List.replicate 32 (0#u8) := by decide
  obtain ⟨append,actual⟩ := bad_append3 h bad (h 0) cells mixed
  obtain ⟨next,append',bytes,success,encoded,_⟩ := goal row master (0#u8) (0#u8) (524287#u64) (h 0) (h 0)
    (badFrontier3 h) (badEmpty3 h) nonzero (by scalar_tac) (by scalar_tac)
    (canonical 0 (by decide)) (bad_frontier_canonical3 h canonical)
    (bad_empty_canonical3 h canonical) (bad_initial_shape3 h)
  have pair : (next,append') = ((⟨524288#u64,bad,nextFrontier3 h⟩ : Tree12),append) := by
    have eq := success.symm.trans actual
    simp only [Result.ok.injEq] at eq
    exact core.result.Result.Ok.inj eq
  have tree := congrArg Prod.fst pair
  dsimp only at tree
  rw [tree,lane_encode_error3 master (0#u8) (0#u8) _ (badEmpty3 h) nonzero (by scalar_tac)
    (by scalar_tac) PoolV1TreeError.RootMismatch (bad_validation3 h bad cells different)] at encoded
  simp only [Result.ok.injEq] at encoded
  cases encoded

#print axioms tree_encode_error3
#print axioms lane_encode_error3
#print axioms lane_encoding_false_of_cells3
end AspisRefine.PoolHash3
end
