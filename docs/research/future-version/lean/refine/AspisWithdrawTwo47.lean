import AspisWithdrawGeneral47

/-! Round 47, part 2c. The two plain hash-level computations of the withdrawal witness for the two-leaf lane: the instances of
`withdrawal_result_validation47` (AspisWithdrawGeneral47.lean:66) at the lane index 2 and the result index 3 (the lane state after
one deposit and the afterstate of one withdrawal). Nothing here evaluates a Poseidon2 value: the old lane's root and frontier are
arbitrary canonical values (`CanonicalWords11`, `CanonicalNodes12`), as in `withdrawal_result_validation4`. -/
set_option autoImplicit false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 AspisRefine.Pool
open AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix22

theorem checked_two_three47 : U64.checked_add 2#u64 1#u64 = some 3#u64 := by decide

theorem withdrawal_result_validation_two47
    (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (master checkpoint lane deployment destination : Array U8 32#usize)
    (old : Lane12) (output : U8) (empty : EmptyRoots12)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldIndex : old.tree.next_leaf_index = 2#u64) (root : CanonicalWords11 old.tree.root)
    (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output))
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (emptyCanonical : CanonicalNodes12 empty) :
    let result := ResultValue47 3#u64 master lane output empty
    aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common47 3#u64 master checkpoint lane deployment old output result)
        (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ()) :=
  withdrawal_result_validation47 2#u64 3#u64 checked_two_three47 (by decide) (by decide) (by decide) row
    master checkpoint lane deployment destination old output empty nonzero oldIndex root nodes routed emptyOk emptyCanonical

#print axioms checked_two_three47
#print axioms withdrawal_result_validation_two47
end AspisRefine.PoolHash4
end
