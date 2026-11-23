import AspisPoolHashWithdrawalValues4

/-! Round 47, part 2a. The two plain hash-level computations of the withdrawal witness at a general lane index.

`late_encode_gen47` is `late_encode_one4` (AspisPoolHashLateEncode4.lean:16) for a lane whose next leaf index is `n` and whose
candidate afterstate index is `m = n + 1` (hypothesis `succ : U64.checked_add n 1 = some m`), instead of 1 and 2.
`withdrawal_result_validation47` is `withdrawal_result_validation4` (AspisPoolHashWithdrawalValues4.lean:35) with the same
change: the result value `ResultValue47 m ..` has next index `m`, the live snapshot of `old` has index `n`. No concrete
Poseidon2 value is evaluated; the frontier of the result is the empty frontier (`empty_frontier22`), valid for every index. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.BorrowFix10 AspisRefine.BorrowFix11 AspisRefine.BorrowFix12 AspisRefine.BorrowFix18 AspisRefine.BorrowFix19 AspisRefine.BorrowFix22
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_tree_profile

@[step] theorem late_encode_gen47 (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (statement : PoolV1PairLatePublicStatementV1) (output : Slice U8)
    (length : output.val.length = 1520) (n m : U64) (succ : U64.checked_add n 1#u64 = some m)
    (before : statement.live_snapshot.next_pair_index = n)
    (after : statement.candidate_afterstate.next_pair_index = m)
    (liveValid : validate_pool_v1_pair_live_snapshot_v1 statement.live_snapshot = .ok (.Ok ()))
    (afterValid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate statement.candidate_afterstate = .ok (.Ok ())) :
    encode_pool_v1_pair_late_public_statement_v1 statement output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 1520 ⦄ := by
  have len : Slice.len output = 1520#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len,length]
  have added : U64.checked_add n 1#u64 = some m := succ
  have eqRow := row (some m) (some m)
  obtain ⟨image,imageOk⟩ := afterstate_encode_success4 statement.candidate_afterstate afterValid
  have offset : Usize.wrapping_add 32#usize 800#usize = 832#usize := usize_add_eq _ _ _ (by scalar_tac)
  unfold encode_pool_v1_pair_late_public_statement_v1
  simp only [len,late_bytes4,bind_ok,bne_self_eq_false,Bool.false_eq_true,ite_false,before,after,
    added,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,eqRow,
    imageOk,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
    pool_afterstate_bytes,POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES,
    POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES,offset,lift]
  simp only [bind_ok,decide_true,decide_false,not_true_eq_false,ite_false]
  step*
  all_goals simp_all only [Slice.length,Array.length_eq,Array.length_to_slice,
    Slice.setSlice!_val,Slice.set_val_eq,List.length_setSlice!,List.length_set]
  all_goals try scalar_tac
  all_goals simp_all only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,
    Slice.length,Array.length_eq,Array.length_to_slice,Slice.setSlice!_val,Slice.set_val_eq,
    List.length_setSlice!,List.length_set]
  all_goals step*
  all_goals simp_all only [Slice.length,Array.length_eq,Array.length_to_slice,Slice.setSlice!_val,
    Slice.set_val_eq,List.length_setSlice!,List.length_set]
  all_goals scalar_tac


open aspis_statement.pool_v1.pair_forest_terminal

def ResultValue47 (m : U64) (master lane : Array U8 32#usize) (output : U8) (empty : EmptyRoots12) : TerminalResult18 :=
  ⟨.Withdrawal,master,lane,output,ZeroDigest11,⟨m,ZeroDigest11,EmptyFrontier22 empty⟩⟩

def Common47 (m : U64) (master checkpoint lane deployment : Array U8 32#usize) (old : Lane12)
    (output : U8) (result : TerminalResult18) :
    aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1 :=
  ⟨master,checkpoint,lane,output,1#u64,ZeroDigest11,
    ⟨⟨master,deployment,old.tree.next_leaf_index,old.tree.next_leaf_index,old.tree.root,old.tree.frontier⟩,
      result.verified_afterstate⟩⟩

theorem withdrawal_result_validation47 (n m : U64) (succ : U64.checked_add n 1#u64 = some m)
    (nPos : n.val < 1048576) (mPos : 0 < m.val) (mBound : m.val ≤ 1048576)
    (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (master checkpoint lane deployment destination : Array U8 32#usize)
    (old : Lane12) (output : U8) (empty : EmptyRoots12)
    (nonzero : ∀ b ∈ [master,checkpoint,lane,deployment,destination], NonzeroBytes18 b)
    (oldIndex : old.tree.next_leaf_index = n) (root : CanonicalWords11 old.tree.root)
    (nodes : CanonicalNodes12 old.tree.frontier)
    (routed : aspis_statement.pool_v1.pair_forest_accounts.pool_v1_pair_forest_output_lane_v1 ZeroDigest11 = .ok (.Ok output))
    (emptyOk : empty_roots.POOL_V1_PAIR_EMPTY_ROOTS = .ok empty) (emptyCanonical : CanonicalNodes12 empty) :
    let result := ResultValue47 m master lane output empty
    aspis_statement.pool_v1.pair_forest_terminal.validate_result result = .ok (.Ok ()) ∧
    aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
      (.Withdrawal (Common47 m master checkpoint lane deployment old output result)
        (WithdrawalValue19 master deployment destination)) result = .ok (.Ok ()) := by
  have masterNz := nonzero master (by simp)
  have checkpointNz := nonzero checkpoint (by simp)
  have laneNz := nonzero lane (by simp)
  have deploymentNz := nonzero deployment (by simp)
  have destinationNz := nonzero destination (by simp)
  dsimp only [NonzeroBytes18] at masterNz checkpointNz laneNz
  let result := ResultValue47 m master lane output empty
  let common := Common47 m master checkpoint lane deployment old output result
  let payment := WithdrawalValue19 master deployment destination
  have outBound := output_lane_bound4 ZeroDigest11 zero_canonical11 output routed
  have frontier := empty_frontier22 empty emptyCanonical m
  have afterValid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate result.verified_afterstate = .ok (.Ok ()) :=
    afterstate_valid4 _ mPos mBound
      zero_canonical11 frontier.1
  obtain ⟨afterImage,afterEncoded⟩ := afterstate_encode_success4 _ afterValid
  dsimp only [result,ResultValue47] at afterEncoded
  have resultValid : validate_result result = .ok (.Ok ()) := by
    unfold validate_result
    simp only [result,ResultValue47,nonzero_compare3 _ masterNz,nonzero_compare3 _ laneNz,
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
        zero_canonical11,zero_canonical11,zero_canonical11,
        by change 0 < (1#u32).val; decide,
        by change (1#u32).val < 1073741824; decide⟩
    · change (1#u64).val ≤ 1048576
      decide
  have publicEncoded := withdrawal_encode_wire payment publicValid
  dsimp only [payment,WithdrawalValue19] at publicEncoded
  dsimp only [common,Common47,result,ResultValue47] at lateOk
  have statementValid : validate_pool_v1_pair_forest_terminal_statement_v1 (.Withdrawal common payment) = .ok (.Ok ()) := by
    unfold validate_pool_v1_pair_forest_terminal_statement_v1
    simp only [PoolV1PairForestTerminalStatementV1.common,bind_ok,common,Common47,
      nonzero_compare3 _ masterNz,nonzero_compare3 _ checkpointNz,nonzero_compare3 _ laneNz,
      Bool.false_eq_true,ite_false,lift,aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_COUNT,
      lane_id_guard3 _ outBound,publicEncoded,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      statement_public_common,payment,WithdrawalValue19,Aeneas.Std.uncurry,
      core.array.equality.PartialEqArray.ne,byte_array_eq3,decide_true,bne_self_eq_false,
      field_array_ne_self3,routed,Array.to_slice_mut,lateOk]
    simp [-List.reduceReplicate,masterNz,checkpointNz,laneNz,Array.repeat_val,result,ResultValue47,
      bind_tc_eq,field_array_eq3,lateOk,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]
  refine ⟨resultValid,?_⟩
  unfold validate_pool_v1_pair_forest_terminal_result_against_statement_v1
  rw [statementValid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  rw [resultValid]
  simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,
    PoolV1PairForestTerminalStatementV1.common,PoolV1PairForestTerminalStatementV1.transition_kind,
    PoolV1PairForestTerminalStatementV1.nullifier,common,Common47,payment,WithdrawalValue19,result,ResultValue47,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Insts.CoreCmpPartialEqPoolV1TransitionKind.eq,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    core.array.equality.PartialEqArray.ne,byte_array_eq3,decide_true,bne_self_eq_false,
    field_array_ne_self3,afterstate_eq_self4,Bool.false_eq_true,ite_false,lift]
  simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    core.array.equality.PartialEqArray.ne,field_array_eq3,afterstate_eq_self4,bind_tc_eq]

#print axioms late_encode_gen47
#print axioms withdrawal_result_validation47
end AspisRefine.PoolHash4
end
