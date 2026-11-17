import AspisPaymentAfterstateWire
import AspisPaymentAfterstateValidation
import AspisPaymentFrontierInverse
import AspisParserHeader

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std AspisRefine.Pool AspisX2
open aspis_statement.pool_v1.pair_terminal
attribute [local irreducible] afterstateWire afterstateHeader frontierImage digestEncoderBytes

theorem pool_afterstate_bytes : POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES = .ok 688#usize := by
  unfold POOL_V1_PAIR_VERIFIED_AFTERSTATE_BYTES POOL_V1_PAIR_VERIFIED_AFTERSTATE_PAYLOAD_BYTES
  exact AspisRefine.Parser.usize_add_result _ _ _ (by decide)

theorem afterstate_wire_slice
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (lo hi : Nat) (hle : lo ≤ hi) (hhi : hi ≤ 48) :
    (afterstateWire a).val.slice lo hi = (afterstateHeader a).val.slice lo hi := by
  unfold afterstateWire
  exact frontier_image_header_slice a.next_frontier (afterstateHeader a) lo hi hle hhi

theorem afterstate_wire_byte
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (k : Nat) (hk : k < 48) :
    (afterstateWire a).val[k]! = (afterstateHeader a).val[k]! := by
  unfold afterstateWire
  simpa only [Aeneas.Std.Array.getElem!_Nat_eq] using
    frontier_image_prefix a.next_frontier (afterstateHeader a) k hk

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- The complete Pool afterstate parser inverts the native verifier byte image. -/
theorem afterstate_decode_wire
    (a : AspisX1.aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (hv : AspisX1.aspis_statement.pool_v1.pair_terminal.validate_verified_afterstate a = .ok (.Ok ())) :
    decode_pool_v1_pair_verified_afterstate_v1 (Array.to_slice (afterstateWire a)) =
      .ok (.Ok (poolPoolV1PairVerifiedAfterstateV1 a)) := by
  have hd := afterstate_validation_digests a hv
  have hc : ∀ j : Fin 20, aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (frontierAt a.next_frontier j) = .ok true := by
    intro j
    exact tree_digest_pool_canonical _ (hd.2 j)
  have hf : decode_afterstate_frontier_v1 (Array.to_slice (afterstateWire a)) = .ok (.Ok a.next_frontier) := by
    unfold afterstateWire
    exact frontier_decode_image a.next_frontier (afterstateHeader a) hc
  have hr := digest_codec_roundtrip a.next_root (tree_digest_pool_canonical _ hd.1)
  have hp := afterstate_validation_transport a hv
  have hb : (afterstateWire a).val.length = 688 := by
    have := (afterstateWire a).property; scalar_tac
  have hi : (core.num.U64.to_le_bytes a.next_pair_index).val.length = 8 := by
    have := (core.num.U64.to_le_bytes a.next_pair_index).property; scalar_tac
  have hn : (digestEncoderBytes a.next_root).val.length = 32 := by
    have := (digestEncoderBytes a.next_root).property; scalar_tac
  have hs0 := afterstate_wire_slice a 0 4 (by omega) (by omega)
  have hs1 := afterstate_wire_slice a 16 48 (by omega) (by omega)
  have hs2 := afterstate_wire_slice a 8 16 (by omega) (by omega)
  have h4 := afterstate_wire_byte a 4 (by omega)
  have h5 := afterstate_wire_byte a 5 (by omega)
  have h6 := afterstate_wire_byte a 6 (by omega)
  have h7 := afterstate_wire_byte a 7 (by omega)
  simp only [List.slice,Nat.reduceSub,List.drop_zero] at hs0 hs1 hs2
  have hw4 : 4 < (afterstateWire a).val.length := by omega
  have hw5 : 5 < (afterstateWire a).val.length := by omega
  have hw6 : 6 < (afterstateWire a).val.length := by omega
  have hw7 : 7 < (afterstateWire a).val.length := by omega
  simp only [getElem!_pos _ _ hw4] at h4
  simp only [getElem!_pos _ _ hw5] at h5
  simp only [getElem!_pos _ _ hw6] at h6
  simp only [getElem!_pos _ _ hw7] at h7
  simp only [poolPoolV1PairVerifiedAfterstateV1] at hp
  simp only [Array.to_slice] at hf
  simp [decode_pool_v1_pair_verified_afterstate_v1,pool_afterstate_bytes,
    core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,core.array.Array.index,core.ops.index.IndexSlice,
    Array.to_slice,Slice.from_val,Slice.len,Slice.length,Slice.index_usize,
    hb,hs0,hs1,hs2,h4,h5,h6,h7,afterstateHeader,Array.from_val,
    List.slice,List.take_append,List.drop_append,List.take_take,List.append_assoc,hi,hn,
    exact,core.array.TryFromArrayCopySlice.try_from,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,hr,hf,hp,poolPoolV1PairVerifiedAfterstateV1,
    u64_bytes_roundtrip,
    core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,liftFun2,
    Slice.Insts.CoreCmpPartialEqSlice,core.slice.cmp.PartialEqSlice.eq,
    core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,core.cmp.impls.PartialEqU8.ne,List.allM,
    POOL_V1_PAIR_VERIFIED_AFTERSTATE_MAGIC,POOL_V1_PAIR_VERIFIER_TRANSPORT_VERSION,
    aspis_statement.pool_v1.pair_tree_profile.POOL_V1_PAIR_TREE_STORAGE_FORMAT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    Aeneas.Std.bind_ok,Aeneas.Std.lift]

#print axioms pool_afterstate_bytes
#print axioms afterstate_wire_slice
#print axioms afterstate_wire_byte
#print axioms afterstate_decode_wire
end AspisRefine.Payment.Codecs
