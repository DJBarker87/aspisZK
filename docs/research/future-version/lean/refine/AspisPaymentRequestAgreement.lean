import AspisPaymentPublicAgreement

set_option autoImplicit false
namespace AspisRefine.Payment.Codecs
open Aeneas Aeneas.Std
unseal Aeneas.Std.Result
attribute [local implicit_reducible] Aeneas.Std.Result

/-- The tag decoder preserves both transition constructors and rejection. -/
theorem transition_read_agreement (tag : U8) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.transition_kind tag =
    mapDecoded poolPoolV1TransitionKind poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind tag) := by
  rw [mapDecoded_outer]
  simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.transition_kind,
    Aeneas.Std.lift,Aeneas.Std.bind_ok]
  split_ifs <;>
    simp [mapOuter,mapInner,poolPoolV1TransitionKind,poolPoolV1PairForestTerminalFormatErrorV1]

#print axioms transition_read_agreement

set_option maxHeartbeats 1000000 in
/-- Whole-domain comparison, including the exactly-320-byte branch. -/
theorem request_read_agreement
    (hn1 : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hn2 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b) := by
  unfold AspisContracts.CoreArraySliceOps.sliceArrayNe at hn1
  unfold AspisContracts.CoreArraySliceOps.poolSliceArrayNe at hn2
  rw [mapDecoded_outer]
  simp only [AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1,
    transition_read_agreement,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalFormatErrorV1.Payment.constructor,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalFormatErrorV1.Payment.constructor,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_VERSION,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.POOL_V1_PAIR_FOREST_TERMINAL_REQUEST_MAGIC,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PROFILE_OFFSET,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PROFILE_OFFSET,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_RELEASE_OFFSET,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_RELEASE_OFFSET,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_POOL_PROGRAM_OFFSET,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_POOL_PROGRAM_OFFSET,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PAYMENT_OFFSET,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.REQUEST_PAYMENT_OFFSET,
    AspisX1.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX2.aspis_statement.pool_v1.format.POOL_V1_DIGEST_ENCODING_VERSION,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromSliceErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisRefine.Pool.request_bytes,verifier_request_size,
    private_transfer_read_agreement,
    withdrawal_read_agreement,
    hn1,
    hn2,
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
    mapInner,
    AspisX1.P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairForestTerminalFormatErrorV1.call_once,
    AspisX2.P.Insts.CoreOpsFunctionFnOnceTuplePoolV1PaymentStatementFormatErrorPoolV1PairForestTerminalFormatErrorV1.call_once]
  codec_walk

#print axioms request_read_agreement
/-- Discharge the named request-codec target without restricting the slice domain. -/
theorem request_codec_agreement
    (hn1 : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hn2 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe) : RequestCodecAgreement :=
  request_read_agreement hn1 hn2

#print axioms request_codec_agreement
end AspisRefine.Payment.Codecs
