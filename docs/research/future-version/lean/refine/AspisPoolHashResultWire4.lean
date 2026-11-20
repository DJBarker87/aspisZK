import AspisPoolHashResultReverse4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace AspisRefine.PoolHash4
open Aeneas Aeneas.Std AspisX2 Aeneas.Std.WP AspisRefine.Pool AspisRefine.Payment.Codecs
open AspisRefine.PoolHash1 AspisRefine.PoolHash3
open aspis_statement.pool_v1.pair_forest_terminal

theorem pool_result_wire4
    (r : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
    (a : Array U8 688#usize)
    (valid : validate_result (poolPoolV1PairForestTerminalResultV1 r) = .ok (.Ok ()))
    (afterstate : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      (poolPoolV1PairVerifiedAfterstateV1 r.verified_afterstate) = .ok (.Ok a)) :
    encode_pool_v1_pair_forest_terminal_result_v1 (poolPoolV1PairForestTerminalResultV1 r) =
      .ok (.Ok (resultWire r a)) := by
  have hs : encode_pool_v1_pair_forest_terminal_result_v1 (poolPoolV1PairForestTerminalResultV1 r)
      ⦃ fun out => out = .Ok (resultWire r a) ⦄ := by
    unfold encode_pool_v1_pair_forest_terminal_result_v1
    rw [valid]
    simp only [bind_ok,core.result.Result.Insts.CoreOpsTry.branch,afterstate,digest_encoder_returns,
      poolPoolV1PairForestTerminalResultV1,core.result.Result.map_err]
    unfold RESULT_MASTER_OFFSET RESULT_SELECTED_LANE_OFFSET RESULT_NULLIFIER_OFFSET RESULT_AFTERSTATE_OFFSET
    step*
    all_goals try (simp_all only [Slice.length,Array.length_to_slice]; scalar_tac)
    congr 1
    apply Aeneas.Std.Array.ext
    simp_all only [Array.set_val_eq]
    cases hk : r.transition_kind <;>
      simp [-List.reduceReplicate,resultWire,Array.from_val,Array.make_val,Array.repeat_val,
        Array.to_slice,List.setSlice!,List.take_append,List.drop_append,List.take_take,List.append_assoc,replicate_set_head3,read_discriminant,UScalar.cast,List.take_of_length_le,
        POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC,POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
        aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,poolPoolV1TransitionKind,hk,
        aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
        List.take_of_length_le (by simp : r.master_account.val.length ≤ 32),
        List.take_of_length_le (by simp : r.selected_lane_account.val.length ≤ 32),
        List.take_of_length_le (by simp : (digestEncoderBytes r.nullifier).val.length ≤ 32),
        List.take_of_length_le (by simp : a.val.length ≤ 688)]
    -- The remaining goals are the two eight-bit transition tags.
    all_goals (apply UScalar.eq_of_val_eq; decide)
  obtain ⟨_,he,rfl⟩ := spec_result hs
  exact he

#print axioms pool_result_wire4
end AspisRefine.PoolHash4
