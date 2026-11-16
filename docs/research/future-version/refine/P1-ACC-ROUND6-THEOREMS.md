# Round 6 complete theorem statements

Every theorem below is in namespace `AspisRefine.Pool`. The definitions and
contracts it mentions are in the linked source modules; contract bodies and
codec abstraction definitions are reproduced below. Hypothesis justifications
and source/model classification are in the Round 6 record.

## AspisPoolRequestDecode

Accepted `P1-ACC-r6-envelope-7`, SHA256 `9e32d3b56724229c83b6702a59c22d5281e095f17732ea7e1a0b219f9b66753e`.

`AspisRefine.Pool.request_decode_wire_of_calls` — `lean/refine/AspisPoolRequestDecode.lean:43`

```lean
theorem request_decode_wire_of_calls
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PoolV1PairForestTerminalRequestV1) (payment : Array U8 216#usize)
    (h0 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_profile
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h1 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.verifier_release
      (Array.repeat 32#usize 0#u8) = .ok false)
    (h2 : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 r.pool_program
      (Array.repeat 32#usize 0#u8) = .ok false)
    (hp : decodePayment r.public (Array.to_slice payment) = .ok (.Ok r.public)) :
    decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice (requestWire r payment)) =
      .ok (.Ok r)
```

## AspisPoolDigestCodec

Accepted `P1-ACC-r6-digest-5`, SHA256 `0cb0dbcc1a6a0a2b9ea815226c02610f946fd023b0e953cca9fca1e59844c69d`.

`AspisRefine.Pool.u32_bytes_roundtrip` — `lean/refine/AspisPoolDigestCodec.lean:7`

```lean
theorem u32_bytes_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x
```

`AspisRefine.Pool.digest_indices` — `lean/refine/AspisPoolDigestCodec.lean:35`

```lean
theorem digest_indices (i : Usize) (h : i.val < 8) :
    (Usize.wrapping_mul i 4#usize).val = 4 * i.val ∧
    (Usize.wrapping_add (Usize.wrapping_mul i 4#usize) 4#usize).val = 4 * i.val + 4 ∧
    (Usize.wrapping_add i 1#usize).val = i.val + 1
```

`AspisRefine.Pool.digest_encode_step` — `lean/refine/AspisPoolDigestCodec.lean:54`

```lean
theorem digest_encode_step (a : Array U32 8#usize) (bytes : Array U8 32#usize)
    (i : Usize) (hi : i.val < 8) :
    encode_digest_canonical_loop.body (digestIter a i) bytes =
      .ok (.cont (digestIter a (Usize.wrapping_add i 1#usize),
        digestPut bytes i.val (a.val[i.val]'(by have
```

## AspisPoolDigestRoundtrip

Accepted `P1-ACC-r6-digest-writer-2`, SHA256 `793eb1bc6ae1b11dece0a664ebd7e019aadb26f907b5315858cb1e798dda1dec`.

`AspisRefine.Pool.digest_eight` — `lean/refine/AspisPoolDigestRoundtrip.lean:11`

```lean
theorem digest_eight (a : Array U32 8#usize) :
    a = Array.make 8#usize [digestAt a 0, digestAt a 1, digestAt a 2, digestAt a 3,
      digestAt a 4, digestAt a 5, digestAt a 6, digestAt a 7]
```

`AspisRefine.Pool.usize_add_eq` — `lean/refine/AspisPoolDigestRoundtrip.lean:21`

```lean
theorem usize_add_eq (a b c : Usize) (h : a.val + b.val = c.val) :
    Usize.wrapping_add a b = c
```

`AspisRefine.Pool.digest_encoder_returns` — `lean/refine/AspisPoolDigestRoundtrip.lean:39`

```lean
theorem digest_encoder_returns (a : Array U32 8#usize) :
    encode_digest_canonical a = .ok (digestEncoderBytes a)
```

`AspisRefine.Pool.word_bytes_length` — `lean/refine/AspisPoolDigestRoundtrip.lean:95`

```lean
theorem word_bytes_length (w : U32) : (core.num.U32.to_le_bytes w).val.length = 4
```

`AspisRefine.Pool.word_take` — `lean/refine/AspisPoolDigestRoundtrip.lean:99`

```lean
theorem word_take (w : U32) (n : Nat) (h : 4 ≤ n) :
    (core.num.U32.to_le_bytes w).val.take n = (core.num.U32.to_le_bytes w).val
```

`AspisRefine.Pool.digest_encoder_bytes` — `lean/refine/AspisPoolDigestRoundtrip.lean:103`

```lean
theorem digest_encoder_bytes (a : Array U32 8#usize) :
    digestEncoderBytes a = digestBytes8 (digestAt a 0) (digestAt a 1)
      (digestAt a 2) (digestAt a 3) (digestAt a 4) (digestAt a 5) (digestAt a 6) (digestAt a 7)
```

## AspisPoolDigestInverse

Accepted `P1-ACC-r6-digest-inverse-2`, SHA256 `a7225605d01ea692bbb7c29f75ca7026c0616bb9e1a50d5885a405bba408f8fe`.

`AspisRefine.Pool.m31_bytes_canonical` — `lean/refine/AspisPoolDigestInverse.lean:7`

```lean
theorem m31_bytes_canonical (x : U32) (hx : x < aspis_core.field.P) :
    aspis_core.field.M31.from_le_bytes (core.num.U32.to_le_bytes x) = .ok (some x)
```

`AspisRefine.Pool.digest_decode_eight` — `lean/refine/AspisPoolDigestInverse.lean:16`

```lean
theorem digest_decode_eight (a0 a1 a2 a3 a4 a5 a6 a7 : U32)
    (h0 : a0 < aspis_core.field.P)
    (h1 : a1 < aspis_core.field.P)
    (h2 : a2 < aspis_core.field.P)
    (h3 : a3 < aspis_core.field.P)
    (h4 : a4 < aspis_core.field.P)
    (h5 : a5 < aspis_core.field.P)
    (h6 : a6 < aspis_core.field.P)
    (h7 : a7 < aspis_core.field.P)
    : decode_digest_canonical (digestBytes8 a0 a1 a2 a3 a4 a5 a6 a7) =
      .ok (.Ok (Array.make 8#usize [a0,a1,a2,a3,a4,a5,a6,a7]))
```

`AspisRefine.Pool.digest_check_eight` — `lean/refine/AspisPoolDigestInverse.lean:87`

```lean
theorem digest_check_eight (a0 a1 a2 a3 a4 a5 a6 a7 : U32) :
    aspis_statement.pool_v1.payment_relation.digest_is_canonical
      (Array.make 8#usize [a0,a1,a2,a3,a4,a5,a6,a7]) = .ok true ↔
    a0 < aspis_core.field.P ∧ a1 < aspis_core.field.P ∧ a2 < aspis_core.field.P ∧ a3 < aspis_core.field.P ∧ a4 < aspis_core.field.P ∧ a5 < aspis_core.field.P ∧ a6 < aspis_core.field.P ∧ a7 < aspis_core.field.P
```

`AspisRefine.Pool.digest_codec_roundtrip` — `lean/refine/AspisPoolDigestInverse.lean:96`

```lean
theorem digest_codec_roundtrip (a : Array U32 8#usize)
    (hc : aspis_statement.pool_v1.payment_relation.digest_is_canonical a = .ok true) :
    decode_digest_canonical (digestEncoderBytes a) = .ok (.Ok a)
```

## AspisPoolPaymentWire

Accepted `P1-ACC-r6-payment-wire-4`, SHA256 `d4b6fa95c296e5b75c4652f6c523ead9941c971a669cdbf2384b3d9476c62836`.

`AspisRefine.Pool.array_take_length` — `lean/refine/AspisPoolPaymentWire.lean:8`

```lean
theorem array_take_length {α : Type} {n : Usize} (a : Array α n) :
    a.val.take n.val = a.val
```

`AspisRefine.Pool.transfer_encode_validated` — `lean/refine/AspisPoolPaymentWire.lean:40`

```lean
theorem transfer_encode_validated (p : PoolV1PrivateTransferPublicV1) (b : Array U8 216#usize)
    (h : encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok b)) :
    validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())
```

`AspisRefine.Pool.withdrawal_encode_validated` — `lean/refine/AspisPoolPaymentWire.lean:51`

```lean
theorem withdrawal_encode_validated (p : PoolV1WithdrawalPublicV1) (b : Array U8 216#usize)
    (h : encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok b)) :
    validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())
```

`AspisRefine.Pool.transfer_encode_wire` — `lean/refine/AspisPoolPaymentWire.lean:64`

```lean
theorem transfer_encode_wire (p : PoolV1PrivateTransferPublicV1)
    (hv : validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok (transferWire p))
```

`AspisRefine.Pool.withdrawal_encode_wire` — `lean/refine/AspisPoolPaymentWire.lean:105`

```lean
theorem withdrawal_encode_wire (p : PoolV1WithdrawalPublicV1)
    (hv : validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok (withdrawalWire p))
```

## AspisPoolPaymentValidation

Accepted `P1-ACC-r6-payment-validation-2`, SHA256 `aca0566d0086cdfd75a8c4b1ff119bad1aefd39d993fd988e7b6585b0bfda05e`.

`AspisRefine.Pool.common_validation_digests` — `lean/refine/AspisPoolPaymentValidation.lean:7`

```lean
theorem common_validation_digests (p : CommonPublicV1)
    (hv : validate_common p = .ok (.Ok ())) :
    digest_is_canonical p.anchor_root = .ok true ∧
    digest_is_canonical p.nullifier = .ok true ∧ p.asset_id < aspis_core.field.P
```

`AspisRefine.Pool.transfer_validation_digests` — `lean/refine/AspisPoolPaymentValidation.lean:26`

```lean
theorem transfer_validation_digests (p : PoolV1PrivateTransferPublicV1)
    (hv : validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    validate_common ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ = .ok (.Ok ()) ∧
    digest_is_canonical p.recipient_commitment = .ok true ∧
    digest_is_canonical p.change_commitment = .ok true
```

`AspisRefine.Pool.withdrawal_validation_digests` — `lean/refine/AspisPoolPaymentValidation.lean:47`

```lean
theorem withdrawal_validation_digests (p : PoolV1WithdrawalPublicV1)
    (hv : validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    validate_common ⟨p.pool,p.deployment_domain,p.anchor_sequence,p.anchor_root,p.nullifier,p.asset_id⟩ = .ok (.Ok ()) ∧
    digest_is_canonical p.change_commitment = .ok true
```

## AspisPoolPaymentInverse

Accepted `P1-ACC-r6-payment-inverse-9`, SHA256 `63417c3d4810d018cc7b972b1a22f2d5c74e7f7be4b6d64f6aa1222c65a0df7f`.

`AspisRefine.Pool.u64_bytes_roundtrip` — `lean/refine/AspisPoolPaymentInverse.lean:8`

```lean
theorem u64_bytes_roundtrip (x : U64) :
    core.num.U64.from_le_bytes (core.num.U64.to_le_bytes x) = x
```

`AspisRefine.Pool.transfer_decode_wire` — `lean/refine/AspisPoolPaymentInverse.lean:25`

```lean
theorem transfer_decode_wire (p : PoolV1PrivateTransferPublicV1)
    (hv : validate_pool_v1_private_transfer_public_v1 p = .ok (.Ok ())) :
    decode_pool_v1_private_transfer_public_v1 (Array.to_slice (transferWire p)) = .ok (.Ok p)
```

`AspisRefine.Pool.withdrawal_decode_wire` — `lean/refine/AspisPoolPaymentInverse.lean:80`

```lean
theorem withdrawal_decode_wire (p : PoolV1WithdrawalPublicV1)
    (hv : validate_pool_v1_withdrawal_public_v1 p = .ok (.Ok ())) :
    decode_pool_v1_withdrawal_public_v1 (Array.to_slice (withdrawalWire p)) = .ok (.Ok p)
```

## AspisPoolRequestRoundtrip

Accepted `P1-ACC-r6-request-roundtrip-1`, SHA256 `feba70de4cdb4afbcd8cd51493a8beb6f57a58699195a47a0b8799412ce8b9c9`.

`AspisRefine.Pool.transfer_codec_roundtrip` — `lean/refine/AspisPoolRequestRoundtrip.lean:8`

```lean
theorem transfer_codec_roundtrip (p : PoolV1PrivateTransferPublicV1) (b : Array U8 216#usize)
    (h : encode_pool_v1_private_transfer_public_v1 p = .ok (.Ok b)) :
    decode_pool_v1_private_transfer_public_v1 (Array.to_slice b) = .ok (.Ok p)
```

`AspisRefine.Pool.withdrawal_codec_roundtrip` — `lean/refine/AspisPoolRequestRoundtrip.lean:17`

```lean
theorem withdrawal_codec_roundtrip (p : PoolV1WithdrawalPublicV1) (b : Array U8 216#usize)
    (h : encode_pool_v1_withdrawal_public_v1 p = .ok (.Ok b)) :
    decode_pool_v1_withdrawal_public_v1 (Array.to_slice b) = .ok (.Ok p)
```

`AspisRefine.Pool.payment_codec_roundtrip` — `lean/refine/AspisPoolRequestRoundtrip.lean:26`

```lean
theorem payment_codec_roundtrip (p : PoolV1PairForestTerminalPaymentV1) (b : Array U8 216#usize)
    (h : encodePayment p = .ok (.Ok b)) :
    decodePayment p (Array.to_slice b) = .ok (.Ok p)
```

`AspisRefine.Pool.request_codec_roundtrip` — `lean/refine/AspisPoolRequestRoundtrip.lean:38`

```lean
theorem request_codec_roundtrip
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (r : PoolV1PairForestTerminalRequestV1) (b : Array U8 320#usize)
    (h : encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)) :
    decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice b) = .ok (.Ok r)
```

## AspisPoolPayoutCodec

Accepted `P1-ACC-r6-payout-codec-3`, SHA256 `49ce70ab50e793bfa090057b6e9cffd3ce15a6ccbf315b45839115db9c0c1417`.

`AspisRefine.Pool.successfulOption_some_iff` — `lean/refine/AspisPoolPayoutCodec.lean:13`

```lean
theorem successfulOption_some_iff {α ε : Type} (r : Result (core.result.Result α ε)) (a : α) :
    successfulOption r = some a ↔ r = .ok (.Ok a)
```

`AspisRefine.Pool.payout_codec_p1` — `lean/refine/AspisPoolPayoutCodec.lean:58`

```lean
theorem payout_codec_p1 (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (context : PoolV1PairForestTerminalRequestV1) :
    ∀ q b, payoutEncode context q = some b → payoutDecode b = some q
```

`AspisRefine.Pool.rebind_request_self` — `lean/refine/AspisPoolPayoutCodec.lean:77`

```lean
theorem rebind_request_self (r : PoolV1PairForestTerminalRequestV1) :
    rebindRequest r (requestPayout r) = some r
```

`AspisRefine.Pool.payout_encode_source` — `lean/refine/AspisPoolPayoutCodec.lean:93`

```lean
theorem payout_encode_source (r : PoolV1PairForestTerminalRequestV1) (b : Array U8 320#usize) :
    payoutEncode r (requestPayout r) = some b ↔
      encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b)
```

```lean
noncomputable def successfulOption {α ε : Type} (r : Result (core.result.Result α ε)) : Option α := by
  classical
  exact if h : ∃ a, r = .ok (.Ok a) then some h.choose else none

theorem successfulOption_some_iff {α ε : Type} (r : Result (core.result.Result α ε)) (a : α) :
    successfulOption r = some a ↔ r = .ok (.Ok a) := by
  classical
  by_cases h : ∃ a, r = .ok (.Ok a)
  · simp only [successfulOption, dif_pos h, Option.some.injEq]
    constructor
    · intro he
      simpa only [he] using h.choose_spec
    · intro he
      exact core.result.Result.Ok.inj (Result.ok_injective (h.choose_spec.symm.trans he))
  · constructor
    · intro he
      simp [successfulOption, h] at he
    · intro he
      exact False.elim (h ⟨a,he⟩)
```

```lean
def rebindRequest (context : PoolV1PairForestTerminalRequestV1)
    (q : AspisPayout.Request (Array U8 32#usize)) : Option PoolV1PairForestTerminalRequestV1 :=
  match context.public with
  | .PrivateTransfer p =>
    some {context with «public» := .PrivateTransfer {p with pool := q.pool, deployment_domain := q.deployment}}
  | .Withdrawal p =>
    if h : q.amount < 2^32 then
      some {context with «public» := .Withdrawal {p with pool := q.pool, deployment_domain := q.deployment, destination_token_account := q.destination, amount := UScalar.ofNatCore (ty := .U32) q.amount h}}
    else none
```

```lean
noncomputable def payoutEncode (context : PoolV1PairForestTerminalRequestV1)
    (q : AspisPayout.Request (Array U8 32#usize)) : Option (Array U8 320#usize) := by
  classical
  exact do
    let r ← rebindRequest context q
    if requestPayout r = q then successfulOption (encode_pool_v1_pair_forest_terminal_request_v1 r) else none

noncomputable def payoutDecode (b : Array U8 320#usize) :
    Option (AspisPayout.Request (Array U8 32#usize)) :=
  (successfulOption (decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice b))).map requestPayout
```

```lean
noncomputable def payoutDecode (b : Array U8 320#usize) :
    Option (AspisPayout.Request (Array U8 32#usize)) :=
  (successfulOption (decode_pool_v1_pair_forest_terminal_request_v1 (Array.to_slice b))).map requestPayout
```

## contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData

Accepted `P1-ACC-r6-form6-contract-1`, SHA256 `1207ef2a68b0b6523bd214056f6a258490162a1076409e73a6cae8d6c0ddc704`.

```lean
namespace AspisX2
open Aeneas Aeneas.Std

abbrev InvocationReturnData := Option (solana_pubkey.Pubkey × alloc.vec.Vec U8)
abbrev InvocationResult := core.result.Result InvocationReturnData solana_program_error.ProgramError
abbrev InvocationSemantics := solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
  InvocationReturnData → Result InvocationResult

def _root_.AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
    (invoke : InvocationSemantics) : Prop :=
  ∀ instruction infos,
    account_write.invoke_for_return_data_v1 instruction infos = invoke instruction infos none
```

## AspisPoolDispatchPlan

Accepted `P1-ACC-r6-dispatch-plan-15`, SHA256 `b3d57cc2c4ba99f243c67189e28772dac4b35dc380c4478e19361e93067ade6c`.

`AspisRefine.Pool.plan_with_bytes_retains` — `lean/refine/AspisPoolDispatchPlan.lean:49`

```lean
theorem plan_with_bytes_retains (bytes : alloc.vec.Vec U8)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan)) :
    plan.request_bytes = bytes
```

`AspisRefine.Pool.plan_encodes_request` — `lean/refine/AspisPoolDispatchPlan.lean:99`

```lean
theorem plan_encodes_request (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot = .ok (.Ok plan)) :
    ∃ b : Array U8 320#usize,
      encode_pool_v1_pair_forest_terminal_request_v1 request = .ok (.Ok b) ∧
      alloc.slice.Slice.to_vec core.clone.CloneU8 (Array.to_slice b) = .ok plan.request_bytes
```

## AspisPoolTerminalValidation

Accepted `P1-ACC-r6-terminal-validation-1`, SHA256 `67703d994f1e680554a80dee4d7e6f6e69b9ff81dabfae3f494aed680bd18f31`.

`AspisRefine.Pool.authenticated_result_calls` — `lean/refine/AspisPoolTerminalValidation.lean:16`

```lean
theorem authenticated_result_calls
    (master_account checkpoint_account lane_account : solana_pubkey.Pubkey)
    (master : PoolV1PairForestMasterV1) (checkpoint : PoolV1PairForestCheckpointV1)
    (lane : PoolV1PairForestLaneStateV1) (output_lane : U8)
    (request : PoolV1PairForestTerminalRequestV1) (result : PoolV1PairForestTerminalResultV1)
    (h : pair_forest.validate_authenticated_terminal_result_v1 master_account checkpoint_account
      lane_account master checkpoint lane output_lane request result = .ok (.Ok ())) :
    ∃ common statement,
      pair_forest.terminal_common_box_v1 master_account checkpoint_account lane_account
        master checkpoint lane output_lane result = .ok common ∧
      terminalStatement common request.public = .ok statement ∧
      validate_pool_v1_pair_forest_terminal_result_against_statement_v1 statement result = .ok (.Ok ())
```

## contracts/SdkTypeModels_poolPubkeyEq

Accepted `P1-ACC-r6-pool-pubkey-contract-2`, SHA256 `92e569dcede36851cd15735448ef345f8a9a6ed9a16dd749b1fd3c97b0ffd572`.

```lean
namespace AspisX2
open Aeneas Aeneas.Std Classical
noncomputable section

def _root_.AspisContracts.SdkTypeModels.poolPubkeyEq : Prop :=
  ∀ p q, solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq p q = .ok (decide (p = q))
```

## AspisPoolRuntimeAcceptance

Accepted `P1-ACC-r6-runtime-acceptance-5`, SHA256 `a5b7e870ea53d03aba94a15c19adb67c87cef1ea9daa104157b3cf376817783f`.

`AspisRefine.Pool.runtime_acceptance_call` — `lean/refine/AspisPoolRuntimeAcceptance.lean:14`

```lean
theorem runtime_acceptance_call {R : Type}
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated, runtimeOut)) :
    ∃ metas infos program data nextRuntime,
      inst.invoke_for_return_data_v1 runtime
        {program_id
```

`AspisRefine.Pool.solana_runtime_acceptance` — `lean/refine/AspisPoolRuntimeAcceptance.lean:88`

```lean
theorem solana_runtime_acceptance
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      plan proof master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ metas infos data,
      invoke {program_id
```

## AspisPoolTerminalRanges

Accepted `P1-ACC-r6-terminal-ranges-2`, SHA256 `9406b14d2bed6bc04db3364c5fe43fbe53c8f12c3736761a2c69eac427d02226`.

`AspisRefine.Pool.wrapping_add_no_wrap_of_le` — `lean/refine/AspisPoolTerminalRanges.lean:7`

```lean
theorem wrapping_add_no_wrap_of_le (x y : Usize)
    (h : x.val ≤ (Usize.wrapping_add x y).val) :
    (Usize.wrapping_add x y).val = x.val + y.val
```

`AspisRefine.Pool.range_index_order` — `lean/refine/AspisPoolTerminalRanges.lean:23`

```lean
theorem range_index_order {α : Type} (s result : Slice α) (start finish : Usize)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      s {start
```

`AspisRefine.Pool.successful_range_add_no_wrap` — `lean/refine/AspisPoolTerminalRanges.lean:32`

```lean
theorem successful_range_add_no_wrap {α : Type} (s result : Slice α) (start delta : Usize)
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α)
      s {start
```

## AspisPoolTerminalVerify

Accepted `P1-ACC-r6-terminal-verify-1`, SHA256 `0c893cf0a0537c547abba7c1d5bb435c55e226168147ba0f59d8cb8f2294972e`.

`AspisRefine.Pool.verify_terminal_calls` — `lean/refine/AspisPoolTerminalVerify.lean:18`

```lean
theorem verify_terminal_calls {H : Type}
    (inst : pair_forest.PairForestTerminalHostV1 H) (program_id : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : U64)
    (host hostOut : H) (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1 inst program_id accounts inputs layout current_slot host =
      .ok (.Ok verified,hostOut)) :
    terminalRangesNoWrap layout ∧
    ∃ master checkpoint lane registry verifier proof verifierCheckpoint authenticated,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts 1#usize = .ok checkpoint ∧
      Slice.index_usize accounts 2#usize = .ok lane ∧
      inst.verify host program_id master checkpoint lane inputs.master.verifier_policy registry
        verifier proof verifierCheckpoint inputs.request current_slot = .ok (.Ok authenticated,hostOut) ∧
      pair_forest.validate_authenticated_terminal_result_v1 master.key checkpoint.key lane.key
        inputs.master inputs.checkpoint inputs.lane inputs.output_lane inputs.request authenticated.value = .ok (.Ok ()) ∧
      verified.authenticated = authenticated
```

## AspisPoolReadonlyAcceptance

Accepted `P1-ACC-r6-readonly-acceptance-3`, SHA256 `cd10696d797e17868763feb3989085d117f01ceecb5b157358d2db7f463b5916`.

`AspisRefine.Pool.byte_vector_copy` — `lean/refine/AspisPoolReadonlyAcceptance.lean:8`

```lean
theorem byte_vector_copy (s : Slice U8) (v : alloc.vec.Vec U8)
    (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = .ok v) : v.slice = s
```

`AspisRefine.Pool.readonly_dispatch_codec_acceptance` — `lean/refine/AspisPoolReadonlyAcceptance.lean:25`

```lean
theorem readonly_dispatch_codec_acceptance
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.dispatch_pair_forest_terminal_readonly_v1 pool_program
      master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint
      request current_slot = .ok (.Ok authenticated)) :
    ∃ (b : Array U8 320#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent data : alloc.vec.Vec U8),
      payoutEncode request (requestPayout request) = some b ∧
      payoutDecode b = some (requestPayout request) ∧
      sent.slice.val = b.val ∧
      invoke {program_id
```

## AspisPoolTerminalAcceptance

Accepted `P1-ACC-r6-terminal-acceptance-1`, SHA256 `ef5172a6f4d5058be4c20d07b6adff07ed25d6c9c5ab30c71ed1846ede253568`.

`AspisRefine.Pool.terminal_codec_acceptance` — `lean/refine/AspisPoolTerminalAcceptance.lean:11`

```lean
theorem terminal_codec_acceptance
    (invoke : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (hpub : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (hne : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program_id : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (current_slot : U64) (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program_id accounts inputs layout current_slot host = .ok (.Ok verified,hostOut)) :
    terminalRangesNoWrap layout ∧
    ∃ (b : Array U8 320#usize) (selected : solana_pubkey.Pubkey)
      (metas : alloc.vec.Vec solana_instruction.account_meta.AccountMeta)
      (infos : Slice solana_account_info.AccountInfo) (sent data : alloc.vec.Vec U8)
      (common : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalCommonV1)
      (statement : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalStatementV1),
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      invoke {program_id
```
