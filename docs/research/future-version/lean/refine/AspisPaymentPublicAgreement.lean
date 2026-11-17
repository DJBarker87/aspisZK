import AspisPaymentCommonAgreement

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std

theorem header_PrivateTransfer (a : Array U8 216#usize) (magic : Array U8 4#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic
        AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer) :=
  payment_header_agreement a magic .PrivateTransfer

#print axioms header_PrivateTransfer

theorem header_Withdrawal (a : Array U8 216#usize) (magic : Array U8 4#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic
        AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal) :=
  payment_header_agreement a magic .Withdrawal

#print axioms header_Withdrawal

theorem private_transfer_read_agreement (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 b =
      mapDecoded poolPoolV1PrivateTransferPublicV1 poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 b) := by
  have unwrap_agreement {T : Type} (inst : core.marker.Copy T)
      (value : core.result.Result T core.array.TryFromSliceError) :
      AspisX2.aspis_statement.atomic_statement.unwrap_fixed_slice inst value =
        AspisX1.aspis_statement.atomic_statement.unwrap_fixed_slice inst value := by rfl
  rw [mapDecoded_outer]
  simp only [header_PrivateTransfer,header_Withdrawal,
    AspisX1.Slice.Insts.CoreCmpPartialEqSlice,AspisX2.Slice.Insts.CoreCmpPartialEqSlice,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1,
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
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1.closure_2.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1.closure_2.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PaymentStatementFormatError.call_once,
    payment_header_agreement,
    unwrap_agreement,
    poolCommon,
    common_read_agreement,
    digest_read_agreement,
    transfer_validation_agreement,
    withdrawal_validation_agreement,
    mapDecoded_outer,
    bind_mapOuter,
    mapOuter_bind,
    mapOuter_ok,
    Aeneas.Std.bind_tc_eq,
    Aeneas.Std.bind_assoc,
    Aeneas.Std.bind_ok,
    Aeneas.Std.lift,
    core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    mapInner]
  codec_walk

#print axioms private_transfer_read_agreement

theorem withdrawal_read_agreement (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 b =
      mapDecoded poolPoolV1WithdrawalPublicV1 poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 b) := by
  have unwrap_agreement {T : Type} (inst : core.marker.Copy T)
      (value : core.result.Result T core.array.TryFromSliceError) :
      AspisX2.aspis_statement.atomic_statement.unwrap_fixed_slice inst value =
        AspisX1.aspis_statement.atomic_statement.unwrap_fixed_slice inst value := by rfl
  rw [mapDecoded_outer]
  simp only [header_PrivateTransfer,header_Withdrawal,
    AspisX1.Slice.Insts.CoreCmpPartialEqSlice,AspisX2.Slice.Insts.CoreCmpPartialEqSlice,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1,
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
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1.closure_1.Insts.CoreOpsFunctionFnOnceTupleAtomicStatementErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PaymentStatementFormatError.call_once,
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PaymentStatementFormatError.call_once,
    payment_header_agreement,
    unwrap_agreement,
    poolCommon,
    common_read_agreement,
    digest_read_agreement,
    transfer_validation_agreement,
    withdrawal_validation_agreement,
    mapDecoded_outer,
    bind_mapOuter,
    mapOuter_bind,
    mapOuter_ok,
    Aeneas.Std.bind_tc_eq,
    Aeneas.Std.bind_assoc,
    Aeneas.Std.bind_ok,
    Aeneas.Std.lift,
    core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    mapInner]
  codec_walk

#print axioms withdrawal_read_agreement
end AspisRefine.Payment.Codecs
