import AspisPoolPaymentWire
import AspisPoolPaymentValidation

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.payment_relation

theorem u64_bytes_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x := by
  apply UScalar.val_eq_imp
  change ((BitVec.fromLEBytes
    ((core.num.U64.to_le_bytes x).val.map U8.bv)).cast (by simp)).toNat = x.val
  rw [BitVec.toNat_cast]
  unfold core.num.U64.to_le_bytes
  rw [Array.from_val]
  have hm : ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv) = x.bv.toLEBytes := by
    simp only [List.map_map]
    exact List.map_id _
  change (BitVec.fromLEBytes ((x.bv.toLEBytes.map (@UScalar.mk .U8)).map U8.bv)).toNat = x.val
  rw [hm, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]
  exact U64.bv_toNat x

set_option maxRecDepth 4096 in
/-- The payment parser on the literal output of a validated transfer. -/
theorem transfer_decode_wire (p : PoolV1PrivateTransferPublicV1)
    (hv : validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    decode_pool_v1_private_transfer_public_v1 (Array.to_slice (transferWire p)) = .ok (.Ok p) := by
  obtain ⟨hcommon,hrecipient,hchange⟩ := transfer_validation_digests p hv
  obtain ⟨hroot,hnull,hasset⟩ := common_validation_digests _ hcommon
  have hdroot := digest_codec_roundtrip p.anchor_root hroot
  have hdnull := digest_codec_roundtrip p.nullifier hnull
  have hdrecipient := digest_codec_roundtrip p.recipient_commitment hrecipient
  have hdchange := digest_codec_roundtrip p.change_commitment hchange
  have hfee : p.fee_payout_token_account.val.length = 32 := by have := p.fee_payout_token_account.property; scalar_tac
  have hdig : p.delivery_digest.val.length = 32 := by have := p.delivery_digest.property; scalar_tac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hr : (digestEncoderBytes p.anchor_root).val.length = 32 := by have := (digestEncoderBytes p.anchor_root).property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by have := (digestEncoderBytes p.nullifier).property; scalar_tac
  have ho : (digestEncoderBytes p.recipient_commitment).val.length = 32 := by have := (digestEncoderBytes p.recipient_commitment).property; scalar_tac
  have hc : (digestEncoderBytes p.change_commitment).val.length = 32 := by have := (digestEncoderBytes p.change_commitment).property; scalar_tac
  have hs : (core.num.U64.to_le_bytes p.anchor_sequence).val.length = 8 := by have := (core.num.U64.to_le_bytes p.anchor_sequence).property; scalar_tac
  have hasset' : ¬ p.asset_id ≥ aspis_core.field.P := by
    simpa only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, Nat.not_le] using hasset
  simp only [ge_iff_le, UScalar.le_equiv] at hasset'
  have h216 (h : 284 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 284 h = 284#usize := by
    apply UScalar.val_eq_imp
    rfl
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp
    rfl
  have htag : (UScalar.mk (read_discriminant aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer).bv : U8).val = 1 := by rfl
  have hzero : (core.num.U32.to_le_bytes 0#u32).val = [0#u8,0#u8,0#u8,0#u8] := by
    simp [core.num.U32.to_le_bytes, BitVec.toLEBytes] <;> decide
  simp [htag, hzero, h216, h32, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, decode_pool_v1_private_transfer_public_v1, require_header, decode_common,
    transferWire, commonBytes, hdroot, hdnull, hdrecipient, hdchange,
    hcommon, hv, hasset', u32_bytes_roundtrip, u64_bytes_roundtrip,
    core.array.TryFromSharedArraySlice.try_from, core.array.TryFromArrayCopySlice.try_from,
    aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.slice.cmp.PartialEqSlice.eq,
    List.allM, core.cmp.PartialEqU8,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize,
    List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc,
    hpool,hdep,hr,hn,ho,hc,hs,hfee,hdig,word_bytes_length,
    POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC, POOL_V1_CANONICAL_FEE,FEE_AMOUNT_OFFSET,FEE_PAYOUT_OFFSET,DELIVERY_DIGEST_OFFSET,
    POOL_V1_PAYMENT_STATEMENT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_OFFSET,DEPLOYMENT_DOMAIN_OFFSET,ANCHOR_SEQUENCE_OFFSET,ANCHOR_ROOT_OFFSET,
    NULLIFIER_OFFSET,ASSET_ID_OFFSET,AMOUNT_OR_RESERVED_OFFSET,
    FIRST_OUTPUT_OR_DESTINATION_OFFSET,SECOND_OUTPUT_OFFSET,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    bind_ok, Aeneas.Std.lift, UScalar.cast]

set_option maxRecDepth 4096 in
/-- The payment parser on the literal output of a validated transfer. -/
theorem withdrawal_decode_wire (p : PoolV1WithdrawalPublicV1)
    (hv : validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    decode_pool_v1_withdrawal_public_v1 (Array.to_slice (withdrawalWire p)) = .ok (.Ok p) := by
  obtain ⟨hcommon,hchange⟩ := withdrawal_validation_digests p hv
  obtain ⟨hroot,hnull,hasset⟩ := common_validation_digests _ hcommon
  have hdroot := digest_codec_roundtrip p.anchor_root hroot
  have hdnull := digest_codec_roundtrip p.nullifier hnull
  have hdchange := digest_codec_roundtrip p.change_commitment hchange
  have hfee : p.fee_payout_token_account.val.length = 32 := by have := p.fee_payout_token_account.property; scalar_tac
  have hdig : p.delivery_digest.val.length = 32 := by have := p.delivery_digest.property; scalar_tac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hr : (digestEncoderBytes p.anchor_root).val.length = 32 := by have := (digestEncoderBytes p.anchor_root).property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by have := (digestEncoderBytes p.nullifier).property; scalar_tac
  have ho : p.destination_token_account.val.length = 32 := by have := p.destination_token_account.property; scalar_tac
  have hc : (digestEncoderBytes p.change_commitment).val.length = 32 := by have := (digestEncoderBytes p.change_commitment).property; scalar_tac
  have hs : (core.num.U64.to_le_bytes p.anchor_sequence).val.length = 8 := by have := (core.num.U64.to_le_bytes p.anchor_sequence).property; scalar_tac
  have hasset' : ¬ p.asset_id ≥ aspis_core.field.P := by
    simpa only [ge_iff_le, UScalar.le_equiv, UScalar.lt_equiv, Nat.not_le] using hasset
  simp only [ge_iff_le, UScalar.le_equiv] at hasset'
  have h216 (h : 284 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 284 h = 284#usize := by
    apply UScalar.val_eq_imp
    rfl
  have h32 (h : 32 < 2 ^ UScalarTy.Usize.numBits) : Usize.ofNatCore 32 h = 32#usize := by
    apply UScalar.val_eq_imp
    rfl
  have htag : (UScalar.mk (read_discriminant aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal).bv : U8).val = 2 := by rfl
  have hzero : (core.num.U32.to_le_bytes 0#u32).val = [0#u8,0#u8,0#u8,0#u8] := by
    simp [core.num.U32.to_le_bytes, BitVec.toLEBytes] <;> decide
  simp [htag, hzero, h216, h32, core.cmp.PartialEq.ne.default, liftFun2,
    core.cmp.impls.PartialEqU8.eq, core.cmp.impls.PartialEqU8.ne, decode_pool_v1_withdrawal_public_v1, require_header, decode_common,
    withdrawalWire, commonBytes, hdroot, hdnull, hdchange,
    hcommon, hv, hasset', u32_bytes_roundtrip, u64_bytes_roundtrip,
    core.array.TryFromSharedArraySlice.try_from, core.array.TryFromArrayCopySlice.try_from,
    aspis_statement.atomic_statement.unwrap_fixed_slice,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    core.cmp.PartialEq.ne.trait_default, core.slice.cmp.PartialEqSlice.eq,
    List.allM, core.cmp.PartialEqU8,
    core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,
    core.slice.index.SliceIndexRangeUsizeSlice.index,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    Array.to_slice, Slice.len, Slice.length, Slice.drop, Array.index_usize,
    List.slice, List.take_append, List.drop_append, List.take_take, List.append_assoc,
    hpool,hdep,hr,hn,ho,hc,hs,hfee,hdig,word_bytes_length,
    POOL_V1_WITHDRAWAL_STATEMENT_MAGIC, POOL_V1_CANONICAL_FEE,FEE_AMOUNT_OFFSET,FEE_PAYOUT_OFFSET,DELIVERY_DIGEST_OFFSET,
    POOL_V1_PAYMENT_STATEMENT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_OFFSET,DEPLOYMENT_DOMAIN_OFFSET,ANCHOR_SEQUENCE_OFFSET,ANCHOR_ROOT_OFFSET,
    NULLIFIER_OFFSET,ASSET_ID_OFFSET,AMOUNT_OR_RESERVED_OFFSET,
    FIRST_OUTPUT_OR_DESTINATION_OFFSET,SECOND_OUTPUT_OFFSET,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    bind_ok, Aeneas.Std.lift, UScalar.cast]

#print axioms u64_bytes_roundtrip
#print axioms transfer_decode_wire
#print axioms withdrawal_decode_wire
end AspisRefine.Pool
