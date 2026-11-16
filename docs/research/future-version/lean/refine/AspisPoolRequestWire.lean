import AspisPoolRequestCodec

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.pair_forest_terminal

set_option maxRecDepth 4096 in
/-- Envelope writing with a symbolic payment: all writes are disjoint,
fixed-size list splices. This helper assumes only the actual subcall results. -/
theorem request_encode_wire_of_calls (r : PoolV1PairForestTerminalRequestV1)
    (payment : Array U8 216#usize)
    (h0 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_profile
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h1 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_release
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.pool_program
      (Array.repeat 32#usize 0#u8) = .ok false)
    (hp : encodePayment r.public = .ok (.Ok payment)) :
    encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok (requestWire r payment)) := by
  have hl0 : r.verifier_profile.val.length = 32 := by have := r.verifier_profile.property; scalar_tac
  have hl1 : r.verifier_release.val.length = 32 := by have := r.verifier_release.property; scalar_tac
  have hl2 : r.pool_program.val.length = 32 := by have := r.pool_program.property; scalar_tac
  have hlp : payment.val.length = 216 := by have := payment.property; scalar_tac
  have ht0 := List.take_of_length_le (l := r.verifier_profile.val) (i := 32) (by omega : r.verifier_profile.val.length ≤ 32)
  have ht1 := List.take_of_length_le (l := r.verifier_release.val) (i := 32) (by omega : r.verifier_release.val.length ≤ 32)
  have ht2 := List.take_of_length_le (l := r.pool_program.val) (i := 32) (by omega : r.pool_program.val.length ≤ 32)
  have htp := List.take_of_length_le (l := payment.val) (i := 216) (by omega : payment.val.length ≤ 216)
  unfold encode_pool_v1_pair_forest_terminal_request_v1
  dsimp only
  rw [h0]
  simp only [bind_ok, Bool.false_eq_true, ite_false]
  rw [h1]
  simp only [bind_ok, Bool.false_eq_true, ite_false]
  rw [h2]
  simp only [bind_ok, Bool.false_eq_true, ite_false]
  cases hr : r.public <;>
    simp only [encodePayment, hr] at hp <;>
    simp only [hp, bind_ok, Aeneas.Std.uncurry,
      core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch] <;>
    simp [bind_ok, Aeneas.Std.uncurry,
      PoolV1PairForestTerminalPaymentV1.transition_kind,
      core.array.Array.index_mut, core.ops.index.IndexMutSlice,
      core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
      core.slice.Slice.copy_from_slice, Array.to_slice, Array.from_slice,
      UScalar.cast, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption, read_discriminant,
      Array.update, Array.repeat, Array.make, Aeneas.Std.lift, Slice.len, Slice.length,
      Slice.drop, List.slice, List.setSlice!, List.take_append, List.drop_append,
      List.take_take, List.append_assoc, hl0, hl1, hl2, hlp,
      POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC, POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
      aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      REQUEST_PROFILE_OFFSET, REQUEST_RELEASE_OFFSET, REQUEST_POOL_PROGRAM_OFFSET,
      REQUEST_PAYMENT_OFFSET, requestWire, paymentTag, hr, ht0, ht1, ht2, htp,
      aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant] <;> rfl

/-- The exact emitted writer on every successful input, with its own payment
subcall. No byte-layout or payment-correctness hypothesis is assumed. -/
theorem request_encode_layout (r : PoolV1PairForestTerminalRequestV1)
    (b : Array U8 320#usize)
    (h : encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)) :
    ∃ payment, encodePayment r.public = .ok (.Ok payment) ∧ b = requestWire r payment := by
  obtain ⟨h0,h1,h2,payment,hp⟩ := request_encode_calls r b h
  have hw := request_encode_wire_of_calls r payment h0 h1 h2 hp
  exact ⟨payment,hp,core.result.Result.Ok.inj (Result.ok_injective (h.symm.trans hw))⟩

#print axioms request_encode_wire_of_calls
#print axioms request_encode_layout
end AspisRefine.Pool
