import AspisWithdrawGeneral47
import AspisWithdrawBase53

/-! Round 53, part 1c. `ResultValue47`, `Common47` and `withdrawal_result_validation47` (AspisWithdrawGeneral47.lean:55-107) with the
digest `z` in place of `ZeroDigest11` in every role (nullifier, anchor root, change commitment, afterstate root). The proof is that of
round 47 with `zc : CanonicalWords11 z` for `zero_canonical11`; no property of `z` other than canonicality and the lane equation
`routed` is used. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.BorrowFix53
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix22
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3 AspisRefine.PoolHash4
open aspis_statement.pool_v1.pair_tree_profile

open aspis_statement.pool_v1.pair_forest_terminal

def ResultValue53 (z : Digest12) (m : U64) (master lane : Array U8 32#usize) (output : U8) (empty : EmptyRoots12) : TerminalResult18 :=
  ⟨.Withdrawal,master,lane,output,z,⟨m,z,EmptyFrontier22 empty⟩⟩

def Common53 (z : Digest12) (m : U64) (master checkpoint lane deployment : Array U8 32#usize) (old : Lane12)
    (output : U8) (result : TerminalResult18) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 :=
  ⟨master,checkpoint,lane,output,1#u64,z,
    ⟨⟨master,deployment,old.tree.next_leaf_index,old.tree.next_leaf_index,old.tree.root,old.tree.frontier⟩,
      result.verified_afterstate⟩⟩

theorem withdrawal_result_validation53 (z : Digest12) (zc : CanonicalWords11 z) (n m : U64) (succ : U64.checked_add n 1#u64 = some m)
    (nPos : n.val < 1048576) (mPos : 0 < m.val) (mBound : m.val ≤ 1048576)
    (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (master checkpoint lane deployment destination : Array U8 32#usize)
    (old : Lane12) (output : U8) (empty : EmptyRoots12)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldIndex : old.tree.next_leaf_index = n) (root : CanonicalWords11 old.tree.root)
    (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 z = .ok (.Ok output))
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (emptyCanonical : CanonicalNodes12 empty) :
    let result := ResultValue53 z m master lane output empty
    aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common53 z m master checkpoint lane deployment old output result)
        (WithdrawalValue53 z master deployment destination)) result = .ok (.Ok ()) := by
  have masterNz := nonzero master (by simp)
  have checkpointNz := nonzero checkpoint (by simp)
  have laneNz := nonzero lane (by simp)
  have deploymentNz := nonzero deployment (by simp)
  have destinationNz := nonzero destination (by simp)
  dsimp only [NonzeroBytes18] at masterNz checkpointNz laneNz
  let result := ResultValue53 z m master lane output empty
  let common := Common53 z m master checkpoint lane deployment old output result
  let payment := WithdrawalValue53 z master deployment destination
  have outBound := output_lane_bound4 z zc output routed
  have frontier := empty_frontier22 empty emptyCanonical m
  have afterValid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate result.verified_afterstate = .ok (.Ok ()) :=
    afterstate_valid4 _ mPos mBound
      zc frontier.1
  obtain ⟨afterImage,afterEncoded⟩ := afterstate_encode_success4 _ afterValid
  dsimp only [result,ResultValue53] at afterEncoded
  have resultValid : validate_result result = .ok (.Ok ()) := by
    unfold validate_result
    simp only [result,ResultValue53,nonzero_compare3 _ masterNz,nonzero_compare3 _ laneNz,
      routed,bind_ok,Bool.false_eq_true,ite_false,bne_self_eq_false,afterEncoded,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  have liveValid : aspis_statement.pool_v1.pair_tree_profile.validate_pool_v1_pair_live_snapshot_v1 common.lane_transition.live_snapshot = .ok (.Ok ()) := by
    apply snapshot_valid4 common.lane_transition.live_snapshot masterNz deploymentNz rfl _ root nodes
    change old.tree.next_leaf_index.val < 1048576
    rw [oldIndex]
    exact nPos
  have before : common.lane_transition.live_snapshot.next_pair_index = n := oldIndex
  have after : common.lane_transition.candidate_afterstate.next_pair_index = m := rfl
  have wireLength : (Array.to_slice (Array.repeat 1520#usize 0#u8)).val.length = 1520 := by
    change Slice.length (Array.to_slice (Array.repeat 1520#usize 0#u8)) = 1520
    rw [Array.length_to_slice]
    rfl
  obtain ⟨late,lateOk,lateSuccess,lateLength⟩ := spec_result (late_encode_gen47 row common.lane_transition
    (Array.to_slice (Array.repeat 1520#usize 0#u8)) wireLength n m succ before after liveValid afterValid)
  obtain ⟨lateResult,lateBytes⟩ := late
  dsimp only at lateSuccess
  subst lateResult
  have publicValid : aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 payment = .ok (.Ok ()) := by
    apply withdrawal_public_valid4 payment
    · exact ⟨masterNz,deploymentNz,destinationNz,
        by change (1#u32).val < 2147483647; decide,
        zc,zc,zc,
        by change 0 < (1#u32).val; decide,
        by change (1#u32).val < 1073741824; decide⟩
    · change (1#u64).val ≤ 1048576
      decide
  have publicEncoded := withdrawal_encode_wire payment publicValid
  dsimp only [payment,WithdrawalValue53] at publicEncoded
  dsimp only [common,Common53,result,ResultValue53] at lateOk
  have statementValid : validate_pool_v1_pair_forest_terminal_statement_v1 (.Withdrawal common payment) = .ok (.Ok ()) := by
    unfold validate_pool_v1_pair_forest_terminal_statement_v1
    simp only [PoolV1PairForestTerminalStatementV1.common,bind_ok,common,Common53,
      nonzero_compare3 _ masterNz,nonzero_compare3 _ checkpointNz,nonzero_compare3 _ laneNz,
      Bool.false_eq_true,ite_false,lift,aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      lane_id_guard3 _ outBound,publicEncoded,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      statement_public_common,payment,WithdrawalValue53,Aeneas.Std.uncurry,
      core.array.equality.PartialEqArray.ne,byte_array_eq3,decide_true,bne_self_eq_false,
      field_array_ne_self3,routed,Array.to_slice_mut,lateOk]
    simp [-List.reduceReplicate,masterNz,checkpointNz,laneNz,Array.repeat_val,result,ResultValue53,
      bind_tc_eq,field_array_eq3,lateOk,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨resultValid,?_⟩
  unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1
  rw [statementValid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [resultValid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    PoolV1PairForestTerminalStatementV1.common,PoolV1PairForestTerminalStatementV1.transition_kind,
    PoolV1PairForestTerminalStatementV1.nullifier,common,Common53,payment,WithdrawalValue53,result,ResultValue53,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Insts.CoreCmpPartialEqPoolV1TransitionKind.eq,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,decide_true,bne_self_eq_false,
    field_array_ne_self3,afterstate_eq_self4,Bool.false_eq_true,ite_false,lift]
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    core.array.equality.PartialEqArray.ne,field_array_eq3,afterstate_eq_self4,bind_tc_eq]

#print axioms withdrawal_result_validation53
end AspisRefine.BorrowFix53
end
