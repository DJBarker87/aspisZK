import AspisPoolHashSnapshotEncode4
import contracts.CoreOptionResultCombinators_poolOptionU64Eq18

set_option autoImplicit false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.PoolHash1 AspisRefine.PoolHash2 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_tree_profile

theorem late_bytes4 : POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES = .ok 1520#usize := by
  unfold POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_BYTES POOL_V1_PAIR_LATE_PUBLIC_STATEMENT_HEADER_BYTES POOL_V1_PAIR_LIVE_SNAPSHOT_BYTES
  rw [AspisRefine.Parser.usize_add_result 32#usize 800#usize 832#usize (by scalar_tac)]
  simp only [bind_ok,pool_afterstate_bytes]
  exact AspisRefine.Parser.usize_add_result 832#usize 688#usize 1520#usize (by scalar_tac)

@[step] theorem late_encode_one4 (row : AspisContracts.CoreOptionResultCombinators.poolOptionU64Eq18)
    (statement : PoolV1PairLatePublicStatementV1) (output : Slice U8)
    (length : output.val.length = 1520) (before : statement.live_snapshot.next_pair_index = 1#u64)
    (after : statement.candidate_afterstate.next_pair_index = 2#u64)
    (liveValid : validate_pool_v1_pair_live_snapshot_v1 statement.live_snapshot = .ok (.Ok ()))
    (afterValid : aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate statement.candidate_afterstate = .ok (.Ok ())) :
    encode_pool_v1_pair_late_public_statement_v1 statement output
      ⦃ fun out => out.1 = .Ok () ∧ out.2.val.length = 1520 ⦄ := by
  have len : Slice.len output = 1520#usize := by apply UScalar.eq_of_val_eq; simp [Slice.len,length]
  have added : U64.checked_add 1#u64 1#u64 = some 2#u64 := by decide
  have eqRow := row (some 2#u64) (some 2#u64)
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

#print axioms late_bytes4
#print axioms late_encode_one4
end AspisRefine.PoolHash4
