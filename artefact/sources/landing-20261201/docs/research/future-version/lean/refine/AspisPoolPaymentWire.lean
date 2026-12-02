import AspisPoolDigestInverse
import AspisPoolRequestDecode

namespace AspisRefine.Pool
open Aeneas Aeneas.Std AspisX2
open aspis_statement.pool_v1.payment_relation

theorem array_take_length {α : Type} {n : Usize} (a : Array α n) :
    a.val.take n.val = a.val :=
  List.take_of_length_le (by have := a.property; scalar_tac)

def commonBytes (p : CommonPublicV1) (tag : U8) : List U8 :=
  [65#u8,83#u8,(if tag = 80#u8 then 67#u8 else 87#u8),80#u8,2#u8, (if tag = 80#u8 then 1#u8 else 2#u8),1#u8,0#u8] ++
  p.pool.val ++ p.deployment_domain.val ++ (core.num.U64.to_le_bytes p.anchor_sequence).val ++
  (digestEncoderBytes p.anchor_root).val ++ (digestEncoderBytes p.nullifier).val ++
  (core.num.U32.to_le_bytes p.asset_id).val

def transferWire (p : PoolV1PrivateTransferPublicV1) : Array U8 284#usize :=
  Array.from (commonBytes ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ 80#u8 ++
    [0#u8,0#u8,0#u8,0#u8] ++ (digestEncoderBytes p.recipient_commitment).val ++
    (digestEncoderBytes p.change_commitment).val ++
    (core.num.U32.to_le_bytes p.fee_amount).val ++ p.fee_payout_token_account.val ++ p.delivery_digest.val)
    (by have := p.pool.property; have := p.deployment_domain.property
        have := p.fee_payout_token_account.property
        have := p.delivery_digest.property
        have := (digestEncoderBytes p.anchor_root).property
        have := (digestEncoderBytes p.nullifier).property
        have := (digestEncoderBytes p.recipient_commitment).property
        have := (digestEncoderBytes p.change_commitment).property
        simp_all [commonBytes, core.num.U64.to_le_bytes, core.num.U32.to_le_bytes])

def withdrawalWire (p : PoolV1WithdrawalPublicV1) : Array U8 284#usize :=
  Array.from (commonBytes ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ 87#u8 ++
    (core.num.U32.to_le_bytes p.amount).val ++ p.destination_token_account.val ++
    (digestEncoderBytes p.change_commitment).val ++
    (core.num.U32.to_le_bytes p.fee_amount).val ++ p.fee_payout_token_account.val ++ p.delivery_digest.val)
    (by have := p.pool.property; have := p.deployment_domain.property
        have := p.fee_payout_token_account.property
        have := p.delivery_digest.property
        have := p.destination_token_account.property
        have := (digestEncoderBytes p.anchor_root).property
        have := (digestEncoderBytes p.nullifier).property
        have := (digestEncoderBytes p.change_commitment).property
        simp_all [commonBytes, core.num.U64.to_le_bytes, core.num.U32.to_le_bytes])

theorem transfer_encode_validated (p : PoolV1PrivateTransferPublicV1) (b : Array U8 284#usize)
    (h : encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok b)) :
    validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ()) := by
  unfold encode_pool_v1_private_transfer_public_v1 at h
  obtain ⟨r, hv, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok unit => cases unit; exact hv
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

theorem withdrawal_encode_validated (p : PoolV1WithdrawalPublicV1) (b : Array U8 284#usize)
    (h : encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok b)) :
    validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ()) := by
  unfold encode_pool_v1_withdrawal_public_v1 at h
  obtain ⟨r, hv, h⟩ := bind_ok_inv _ _ _ h
  cases r with
  | Ok unit => cases unit; exact hv
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h

set_option maxRecDepth 4096 in
/-- Successful validation suffices for the actual writer's literal byte layout. -/
theorem transfer_encode_wire (p : PoolV1PrivateTransferPublicV1)
    (hv : validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok (transferWire p)) := by
  have hfee : p.fee_payout_token_account.val.length = 32 := by have := p.fee_payout_token_account.property; scalar_tac
  have hdig : p.delivery_digest.val.length = 32 := by have := p.delivery_digest.property; scalar_tac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hr : (digestEncoderBytes p.anchor_root).val.length = 32 := by have := (digestEncoderBytes p.anchor_root).property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by have := (digestEncoderBytes p.nullifier).property; scalar_tac
  have ho : (digestEncoderBytes p.recipient_commitment).val.length = 32 := by have := (digestEncoderBytes p.recipient_commitment).property; scalar_tac
  have hc : (digestEncoderBytes p.change_commitment).val.length = 32 := by have := (digestEncoderBytes p.change_commitment).property; scalar_tac
  simp [encode_pool_v1_private_transfer_public_v1, hv, transfer_common, encode_common,
    digest_encoder_returns, aspis_core.field.M31.to_le_bytes, array_take_length, transferWire, commonBytes,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.to_slice, Array.from_slice,
    Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop,
    List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.take_take, List.append_assoc, word_bytes_length,
    hpool,hdep,hr,hn,ho,hc,hfee,hdig,POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
    POOL_V1_PAYMENT_STATEMENT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_OFFSET,DEPLOYMENT_DOMAIN_OFFSET,ANCHOR_SEQUENCE_OFFSET,ANCHOR_ROOT_OFFSET,
    NULLIFIER_OFFSET,ASSET_ID_OFFSET,AMOUNT_OR_RESERVED_OFFSET,
    FIRST_OUTPUT_OR_DESTINATION_OFFSET,SECOND_OUTPUT_OFFSET,FEE_AMOUNT_OFFSET,FEE_PAYOUT_OFFSET,DELIVERY_DIGEST_OFFSET,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    UScalar.cast, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption]
  <;> simp only [List.take_of_length_le (by omega : p.pool.val.length ≤ 32),
    List.take_of_length_le (by omega : p.deployment_domain.val.length ≤ 32),
    List.take_of_length_le (by have := (core.num.U64.to_le_bytes p.anchor_sequence).property; scalar_tac : (core.num.U64.to_le_bytes p.anchor_sequence).val.length ≤ 8),
    List.take_of_length_le (by omega : (digestEncoderBytes p.anchor_root).val.length ≤ 32),
    List.take_of_length_le (by omega : (digestEncoderBytes p.nullifier).val.length ≤ 32),
    word_take p.asset_id 4 (by decide), word_take p.fee_amount 4 (by decide),
    List.take_of_length_le (by omega : p.fee_payout_token_account.val.length ≤ 32),
    List.take_of_length_le (by omega : p.delivery_digest.val.length ≤ 32),
    List.take_of_length_le (by omega : (digestEncoderBytes p.change_commitment).val.length ≤ 32)]
  <;> try simp only [List.take_of_length_le (by omega : (digestEncoderBytes p.recipient_commitment).val.length ≤ 32)]
  <;> rfl

set_option maxRecDepth 4096 in
/-- Successful validation suffices for the actual writer's literal byte layout. -/
theorem withdrawal_encode_wire (p : PoolV1WithdrawalPublicV1)
    (hv : validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok (withdrawalWire p)) := by
  have hfee : p.fee_payout_token_account.val.length = 32 := by have := p.fee_payout_token_account.property; scalar_tac
  have hdig : p.delivery_digest.val.length = 32 := by have := p.delivery_digest.property; scalar_tac
  have hpool : p.pool.val.length = 32 := by have := p.pool.property; scalar_tac
  have hdep : p.deployment_domain.val.length = 32 := by have := p.deployment_domain.property; scalar_tac
  have hr : (digestEncoderBytes p.anchor_root).val.length = 32 := by have := (digestEncoderBytes p.anchor_root).property; scalar_tac
  have hn : (digestEncoderBytes p.nullifier).val.length = 32 := by have := (digestEncoderBytes p.nullifier).property; scalar_tac
  have ho : p.destination_token_account.val.length = 32 := by have := p.destination_token_account.property; scalar_tac
  have hc : (digestEncoderBytes p.change_commitment).val.length = 32 := by have := (digestEncoderBytes p.change_commitment).property; scalar_tac
  simp [encode_pool_v1_withdrawal_public_v1, hv, withdrawal_common, encode_common,
    digest_encoder_returns, aspis_core.field.M31.to_le_bytes, array_take_length, withdrawalWire, commonBytes,
    core.result.Result.Insts.CoreOpsTry.branch, bind_ok, Aeneas.Std.lift,
    core.array.Array.index_mut, core.ops.index.IndexMutSlice,
    core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
    core.slice.Slice.copy_from_slice, Array.to_slice, Array.from_slice,
    Array.update, Array.repeat, Slice.len, Slice.length, Slice.drop,
    List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.take_take, List.append_assoc, word_bytes_length,
    hpool,hdep,hr,hn,ho,hc,hfee,hdig,POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
    POOL_V1_PAYMENT_STATEMENT_VERSION,
    aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    POOL_OFFSET,DEPLOYMENT_DOMAIN_OFFSET,ANCHOR_SEQUENCE_OFFSET,ANCHOR_ROOT_OFFSET,
    NULLIFIER_OFFSET,ASSET_ID_OFFSET,AMOUNT_OR_RESERVED_OFFSET,
    FIRST_OUTPUT_OR_DESTINATION_OFFSET,SECOND_OUTPUT_OFFSET,FEE_AMOUNT_OFFSET,FEE_PAYOUT_OFFSET,DELIVERY_DIGEST_OFFSET,
    aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
    UScalar.cast, UScalar.tryMk, UScalar.tryMkOpt, Result.ofOption]
  <;> simp only [List.take_of_length_le (by omega : p.pool.val.length ≤ 32),
    List.take_of_length_le (by omega : p.deployment_domain.val.length ≤ 32),
    List.take_of_length_le (by have := (core.num.U64.to_le_bytes p.anchor_sequence).property; scalar_tac : (core.num.U64.to_le_bytes p.anchor_sequence).val.length ≤ 8),
    List.take_of_length_le (by omega : (digestEncoderBytes p.anchor_root).val.length ≤ 32),
    List.take_of_length_le (by omega : (digestEncoderBytes p.nullifier).val.length ≤ 32),
    word_take p.asset_id 4 (by decide), word_take p.fee_amount 4 (by decide),
    List.take_of_length_le (by omega : p.fee_payout_token_account.val.length ≤ 32),
    List.take_of_length_le (by omega : p.delivery_digest.val.length ≤ 32), word_take p.amount 4 (by decide),
    List.take_of_length_le (by omega : p.destination_token_account.val.length ≤ 32),
    List.take_of_length_le (by omega : (digestEncoderBytes p.change_commitment).val.length ≤ 32)]
  <;> rfl

#print axioms transfer_encode_validated
#print axioms withdrawal_encode_validated
#print axioms transfer_encode_wire
#print axioms withdrawal_encode_wire
end AspisRefine.Pool
