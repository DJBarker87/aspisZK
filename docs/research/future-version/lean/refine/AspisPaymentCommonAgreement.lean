import AspisPaymentValidationAgreement

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

def poolCommon (p : AspisX1.aspis_statement.pool_v1.payment_relation.CommonPublicV1) :
    AspisX2.aspis_statement.pool_v1.payment_relation.CommonPublicV1 :=
  ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩

theorem transfer_discriminant_agreement :
    read_discriminant AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer =
    read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer := by rfl

theorem withdrawal_discriminant_agreement :
    read_discriminant AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal =
    read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal := by rfl

#print axioms transfer_discriminant_agreement
#print axioms withdrawal_discriminant_agreement

theorem payment_header_agreement (a : Array U8 216#usize) (magic : Array U8 4#usize)
    (kind : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic (poolPoolV1TransitionKind kind) =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic kind) := by
  cases kind
  all_goals
    rw [mapDecoded_outer]
    simp only [transfer_discriminant_agreement,withdrawal_discriminant_agreement,AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.read_discriminant,poolPoolV1TransitionKind,
      AspisX1.aspis_statement.pool_v1.payment_relation.require_header,
      AspisX2.aspis_statement.pool_v1.payment_relation.require_header,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES,
      AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES,
      AspisX1.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
      AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
      AspisX1.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
      AspisX2.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
      AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
      AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
      AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
      AspisX1.aspis_core.field.P,
      AspisX2.aspis_core.field.P,
      AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
      AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,Aeneas.Std.lift,Aeneas.Std.bind_ok]
    codec_walk

#print axioms payment_header_agreement

theorem common_read_agreement (a : Array U8 216#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_common a =
      mapDecoded poolCommon poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_common a) := by
  have unwrap_agreement {T : Type} (inst : core.marker.Copy T)
      (value : core.result.Result T core.array.TryFromSliceError) :
      AspisX2.aspis_statement.atomic_statement.unwrap_fixed_slice inst value =
        AspisX1.aspis_statement.atomic_statement.unwrap_fixed_slice inst value := by rfl
  rw [mapDecoded_outer]
  simp only [AspisX1.aspis_statement.pool_v1.payment_relation.decode_common,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_common,
    common_validation_agreement,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_BYTES,
    AspisX1.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.AMOUNT_OR_RESERVED_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.ASSET_ID_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.NULLIFIER_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.ANCHOR_ROOT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.ANCHOR_SEQUENCE_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.DEPLOYMENT_DOMAIN_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PAYMENT_STATEMENT_VERSION,
    AspisX1.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.SECOND_OUTPUT_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
    AspisX2.aspis_statement.pool_v1.payment_relation.FIRST_OUTPUT_OR_DESTINATION_OFFSET,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_WITHDRAWAL_STATEMENT_MAGIC,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_CANONICAL_FEE,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_CANONICAL_FEE,
    AspisX1.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
    AspisX2.aspis_statement.pool_v1.payment_relation.POOL_V1_PRIVATE_TRANSFER_STATEMENT_MAGIC,
    AspisX1.aspis_core.field.P,
    AspisX2.aspis_core.field.P,
    AspisX1.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
    AspisX2.aspis_statement.pool_v1.incremental_merkle.POOL_V1_LEAF_CAPACITY,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_TREE_DEPTH,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_common.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_common.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_common.closure.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_common.closure.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    unwrap_agreement,
    digest_read_agreement,
    digest_canonical_agreement,
    mapDecoded_outer,
    bind_mapOuter,
    mapOuter_bind,
    mapOuter_ok,
    Aeneas.Std.bind_assoc,
    Aeneas.Std.bind_ok,
    Aeneas.Std.lift,
    core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    mapInner]
  codec_walk

#print axioms common_read_agreement
end AspisRefine.Payment.Codecs
