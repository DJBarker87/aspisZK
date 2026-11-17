import AspisPaymentDigestImage
import AspisPoolDispatchPlan

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisX1 AspisRefine.Pool
open aspis_statement.pool_v1.pair_forest_terminal

/-- A successful result encoder has passed its native validator. -/
theorem result_encode_validated (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    validate_result r = .ok (.Ok ()) := by
  unfold encode_pool_v1_pair_forest_terminal_result_v1 at h
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,Aeneas.Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    simp at h
  | Ok u => cases u; exact hv

/-- The validator itself derives success of the nested afterstate encoder. -/
theorem result_validation_afterstate (r : PoolV1PairForestTerminalResultV1)
    (h : validate_result r = .ok (.Ok ())) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a) := by
  unfold validate_result at h
  pool_reject_true
  pool_reject_true
  obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
  cases v with
  | Err e =>
    simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      validate_result.closure.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairForestAccountErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once] at h
  | Ok lane =>
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
      Aeneas.Std.bind_ok] at h
    split at h
    · simp at h
    · obtain ⟨v,hv,h⟩ := bind_ok_inv _ _ _ h
      cases v with
      | Ok a => exact ⟨a,hv⟩
      | Err e =>
        simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          validate_result.closure_1.Insts.CoreOpsFunctionFnOnceTuplePoolV1PairVerifierTransportErrorV1PoolV1PairForestTerminalFormatErrorV1.call_once] at h

#print axioms result_validation_afterstate

/-- Fixed result envelope, with the native afterstate image kept symbolic. -/
def resultWire (r : PoolV1PairForestTerminalResultV1) (afterstate : Array U8 688#usize) :
    Array U8 792#usize :=
  Array.from ([65#u8,83#u8,82#u8,56#u8,1#u8,
      (match r.transition_kind with | .PrivateTransfer => 1#u8 | .Withdrawal => 2#u8),
      1#u8,r.output_lane] ++ r.master_account.val ++ r.selected_lane_account.val ++
      (AspisRefine.Pool.digestEncoderBytes r.nullifier).val ++ afterstate.val)
    (by have := r.master_account.property; have := r.selected_lane_account.property
        have := (AspisRefine.Pool.digestEncoderBytes r.nullifier).property
        have := afterstate.property; simp_all)

set_option maxRecDepth 4096 in
/-- The result envelope writes disjoint fixed-size slices. The premises are
native subcall results; this helper asserts no decoder inverse. -/
theorem result_encode_wire (r : PoolV1PairForestTerminalResultV1)
    (a : Array U8 688#usize)
    (hv : validate_result r = .ok (.Ok ()))
    (ha : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a)) :
    encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok (resultWire r a)) := by
  have hm : r.master_account.val.length = 32 := by have := r.master_account.property; scalar_tac
  have hl : r.selected_lane_account.val.length = 32 := by have := r.selected_lane_account.property; scalar_tac
  have hn : (AspisRefine.Pool.digestEncoderBytes r.nullifier).val.length = 32 := by
    have := (AspisRefine.Pool.digestEncoderBytes r.nullifier).property; scalar_tac
  have hab : a.val.length = 688 := by have := a.property; scalar_tac
  unfold encode_pool_v1_pair_forest_terminal_result_v1
  rw [hv]
  simp only [Aeneas.Std.bind_ok,core.result.Result.Insts.CoreOpsTry.branch]
  cases hk : r.transition_kind <;>
    simp [Aeneas.Std.bind_ok,Aeneas.Std.uncurry,Aeneas.Std.lift,
      core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,ha,
      verifier_digest_image,
      core.array.Array.index_mut,core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice,Array.to_slice,Array.from_slice,
      UScalar.cast,UScalar.tryMk,UScalar.tryMkOpt,Result.ofOption,read_discriminant,
      Array.update,Array.repeat,Array.make,Slice.len,Slice.length,
      Slice.drop,List.slice,List.setSlice!,List.take_append,List.drop_append,
      List.take_take,List.append_assoc,hm,hl,hn,hab,
      POOL_V1_PAIR_FOREST_TERMINAL_RESULT_MAGIC,POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      RESULT_MASTER_OFFSET,RESULT_SELECTED_LANE_OFFSET,RESULT_NULLIFIER_OFFSET,RESULT_AFTERSTATE_OFFSET,
      resultWire,hk,aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
      List.take_of_length_le] <;> rfl

/-- Layout on every successful verifier result encoding, without an image premise. -/
theorem result_encode_layout (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a) ∧ b = resultWire r a := by
  have hv := result_encode_validated r b h
  obtain ⟨a,ha⟩ := result_validation_afterstate r hv
  have hw := result_encode_wire r a hv ha
  exact ⟨a,ha,core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans hw))⟩

#print axioms result_encode_layout
#print axioms result_encode_validated
#print axioms result_encode_wire
end AspisRefine.Payment.Codecs
