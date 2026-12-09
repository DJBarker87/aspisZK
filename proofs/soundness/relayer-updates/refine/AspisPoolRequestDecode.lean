import AspisPoolRequestWire

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal
open aspis_statement.pool_v1.payment_relation

def decodePayment (p : PoolV1PairForestTerminalPaymentV1) (s : Slice U8) :
    Result (core.result.Result PoolV1PairForestTerminalPaymentV1 PoolV1PaymentStatementFormatError) :=
  match p with
  | .PrivateTransfer _ => do
    let r ← decode_pool_v1_private_transfer_public_v1 s
    .ok (match r with | .Ok p => .Ok (.PrivateTransfer p) | .Err e => .Err e)
  | .Withdrawal _ => do
    let r ← decode_pool_v1_withdrawal_public_v1 s
    .ok (match r with | .Ok p => .Ok (.Withdrawal p) | .Err e => .Err e)

private theorem transition_transfer : transition_kind 1#u8 =
    .ok (.Ok aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer) := by
  have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  simp only [transition_kind, Aeneas.Std.lift, bind_ok, h1, h2]
  simp

private theorem transition_withdrawal : transition_kind 2#u8 =
    .ok (.Ok aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal) := by
  have h1 : UScalar.cast .U8 (U8.wrapping_add 1#u8 0#u8) = 1#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  have h2 : UScalar.cast .U8 (U8.wrapping_add 2#u8 0#u8) = 2#u8 := by
    unfold UScalar.cast U8.wrapping_add
    decide
  simp only [transition_kind, Aeneas.Std.lift, bind_ok, h1, h2]
  simp

set_option maxRecDepth 4096 in
/-- Exact envelope decoder composition. The payment premise is a local subcall
interface; it is not the still-open payment round-trip theorem. -/
theorem request_decode_wire_of_calls
    (r : PoolV1PairForestTerminalRequestV1) (payment : Array U8 284#usize)
    (h0 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_profile
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h1 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_release
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.pool_program
      (Array.repeat 32#usize 0#u8) = .ok false)
    (hp : decodePayment r.public (Array.to_slice payment) = .ok (.Ok r.public)) :
    decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice (requestWire r payment)) =
      .ok (.Ok r) := by
  have hl0 : r.verifier_profile.val.length = 32 := by have := r.verifier_profile.property; scalar_tac
  have hl1 : r.verifier_release.val.length = 32 := by have := r.verifier_release.property; scalar_tac
  have hl2 : r.pool_program.val.length = 32 := by have := r.pool_program.property; scalar_tac
  have hlp : payment.val.length = 284 := by have := payment.property; scalar_tac
  unfold decode_pool_v1_pair_forest_terminal_request_v1
  rw [request_bytes]
  cases hr : r.public <;> simp only [decodePayment, hr] at hp
  all_goals
    obtain ⟨res, hd, he⟩ := bind_ok_inv _ _ _ hp
    cases res <;> simp at he
    subst_vars
    simp only [Array.to_slice] at hd
    simp [requestWire, paymentTag, hr, bind_ok, Aeneas.Std.lift, hd, h0, h1, h2,
      core.array.TryFromArrayCopySlice.try_from, Array.from_slice,
      core.array.Array.index, core.ops.index.IndexSlice,
      core.slice.index.SliceIndexRangeFullSlice.index,
      core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
      Slice.Insts.CoreCmpPartialEqSlice, core.slice.cmp.PartialEqSlice.eq, core.cmp.PartialEqU8,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
      UScalar.cast, Slice.drop, Slice.from_val,
      core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      core.slice.index.SliceIndexRangeUsizeSlice.index,
      Array.to_slice, Slice.len, Slice.length, Slice.index_usize, List.slice,
      List.take_append, List.drop_append, List.take_take, List.append_assoc,
      hl0, hl1, hl2, hlp,
      POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC, POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      transition_transfer, transition_withdrawal, REQUEST_PROFILE_OFFSET, REQUEST_RELEASE_OFFSET,
      REQUEST_POOL_PROGRAM_OFFSET, REQUEST_PAYMENT_OFFSET]
    cases r
    simp_all

#print axioms request_decode_wire_of_calls
end AspisRefine.Pool
