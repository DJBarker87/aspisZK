# Round 18 source statements
Status: target not yet established. Compile status is determined separately by the final-source index; a declaration in this inventory is not a claim of successful elaboration.

## docs/research/future-version/lean/refine/AspisPaymentAfterstateWire.lean

### afterstate_encode_validated — docs/research/future-version/lean/refine/AspisPaymentAfterstateWire.lean:25

```lean
theorem afterstate_encode_validated (a : PoolV1PairVerifiedAfterstateV1)
    (b : Array U8 688#usize)
    (h : encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok b)) :
    validate_verified_afterstate a = .ok (.Ok ())
```

### verifier_frontier_image — docs/research/future-version/lean/refine/AspisPaymentAfterstateWire.lean:38

```lean
theorem verifier_frontier_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    encode_pool_v1_pair_verified_afterstate_v1_loop (frontierIter a 0#usize) bytes =
      .ok (frontierImage a bytes)
```

### afterstate_encode_wire — docs/research/future-version/lean/refine/AspisPaymentAfterstateWire.lean:48

```lean
theorem afterstate_encode_wire (a : PoolV1PairVerifiedAfterstateV1)
    (hv : validate_verified_afterstate a = .ok (.Ok ())) :
    encode_pool_v1_pair_verified_afterstate_v1 a = .ok (.Ok (afterstateWire a))
```

## docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean

### mapOuter_bind — docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:14

```lean
theorem mapOuter_bind {α β γ : Type} (f : β → γ) (r : Result α) (k : α → Result β) :
    mapOuter f (Aeneas.Std.bind r k) = Aeneas.Std.bind r (fun x => mapOuter f (k x))
```

### bind_mapOuter — docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:18

```lean
theorem bind_mapOuter {α β γ : Type} (f : α → β) (r : Result α) (k : β → Result γ) :
    Aeneas.Std.bind (mapOuter f r) k = Aeneas.Std.bind r (fun x => k (f x))
```

### mapOuter_ok — docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:22

```lean
theorem mapOuter_ok {α β : Type} (f : α → β) (x : α) :
    mapOuter f (.ok x) = .ok (f x)
```

### mapDecoded_outer — docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:30

```lean
theorem mapDecoded_outer {α β ε δ : Type} (f : α → β) (g : ε → δ)
    (r : Result (core.result.Result α ε)) : mapDecoded f g r = mapOuter (mapInner f g) r
```

### bind_same — docs/research/future-version/lean/refine/AspisPaymentCodecTransport.lean:37

```lean
theorem bind_same {α β : Type} (r : Result α) (k l : α → Result β)
    (h : ∀ x, k x = l x) : Aeneas.Std.bind r k = Aeneas.Std.bind r l
```

## docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean

### transfer_discriminant_agreement — docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:11

```lean
theorem transfer_discriminant_agreement :
    read_discriminant AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer =
    read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer
```

### withdrawal_discriminant_agreement — docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:15

```lean
theorem withdrawal_discriminant_agreement :
    read_discriminant AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal =
    read_discriminant AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal
```

### payment_header_agreement — docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:22

```lean
theorem payment_header_agreement (a : Array U8 216#usize) (magic : Array U8 4#usize)
    (kind : AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic (poolPoolV1TransitionKind kind) =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic kind)
```

### common_read_agreement — docs/research/future-version/lean/refine/AspisPaymentCommonAgreement.lean:68

```lean
theorem common_read_agreement (a : Array U8 216#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_common a =
      mapDecoded poolCommon poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_common a)
```

## docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean

### field_byte_read_agreement — docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:8

```lean
theorem field_byte_read_agreement (a : Array U8 4#usize) :
    AspisX2.aspis_core.field.M31.from_le_bytes a = AspisX1.aspis_core.field.M31.from_le_bytes a
```

### itree_bind_ok — docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:21

```lean
theorem itree_bind_ok {α β : Type} (x : α) (k : α → Result β) :
    Aeneas.Data.Coinductive.ITree.bind (.ok x : Result α) k = k x
```

### mapOuter_itree_bind — docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:25

```lean
theorem mapOuter_itree_bind {α β γ : Type} (f : β → γ) (r : Result α)
    (k : α → Result β) :
    mapOuter f (Aeneas.Data.Coinductive.ITree.bind r k) =
      Aeneas.Data.Coinductive.ITree.bind r (fun x => mapOuter f (k x))
```

### digest_read_agreement — docs/research/future-version/lean/refine/AspisPaymentDigestAgreement.lean:116

```lean
theorem digest_read_agreement (a : Array U8 32#usize) :
    AspisX2.aspis_statement.atomic_statement.decode_digest_canonical a =
      mapDecoded id (fun _ => AspisX2.aspis_statement.atomic_statement.AtomicStatementError.NonCanonicalDigest)
        (AspisX1.aspis_statement.atomic_statement.decode_digest_canonical a)
```

## docs/research/future-version/lean/refine/AspisPaymentDigestImage.lean

### verifier_digest_image — docs/research/future-version/lean/refine/AspisPaymentDigestImage.lean:9

```lean
theorem verifier_digest_image (a : Array U32 8#usize) :
    AspisX1.aspis_statement.atomic_statement.encode_digest_canonical a =
      .ok (AspisRefine.Pool.digestEncoderBytes a)
```

## docs/research/future-version/lean/refine/AspisPaymentFrontierCanonical.lean

### frontier_validation_next — docs/research/future-version/lean/refine/AspisPaymentFrontierCanonical.lean:11

```lean
theorem frontier_validation_next (a : Array (Array U32 8#usize) 20#usize)
    (i : Usize) (hi : i.val < 20)
    (h : validate_verified_afterstate_loop a i = .ok (.Ok ())) :
    aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true ∧
    validate_verified_afterstate_loop a (Usize.wrapping_add i 1#usize) = .ok (.Ok ())
```

### frontier_validation_all — docs/research/future-version/lean/refine/AspisPaymentFrontierCanonical.lean:36

```lean
theorem frontier_validation_all (a : Array (Array U32 8#usize) 20#usize)
    (h : validate_verified_afterstate_loop a 0#usize = .ok (.Ok ())) :
    ∀ i : Fin 20, aspis_statement.pool_v1.pair_tree_profile.digest_is_canonical
      (a.val[i.val]'(by have := a.property; scalar_tac)) = .ok true
```

## docs/research/future-version/lean/refine/AspisPaymentFrontierImage.lean

### frontier_encode_image — docs/research/future-version/lean/refine/AspisPaymentFrontierImage.lean:36

```lean
theorem frontier_encode_image (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) :
    encode_pool_v1_pair_verified_afterstate_v1_loop (frontierIter a 0#usize) bytes =
      .ok (frontierImage a bytes)
```

## docs/research/future-version/lean/refine/AspisPaymentFrontierStep.lean

### frontier_indices — docs/research/future-version/lean/refine/AspisPaymentFrontierStep.lean:17

```lean
theorem frontier_indices (i : Usize) (h : i.val < 20) :
    (Usize.wrapping_mul 32#usize i).val = 32*i.val ∧
    (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)).val = 48+32*i.val ∧
    (Usize.wrapping_add (Usize.wrapping_add 48#usize (Usize.wrapping_mul 32#usize i)) 32#usize).val = 80+32*i.val ∧
    (Usize.wrapping_add i 1#usize).val = i.val+1
```

### frontier_encode_step — docs/research/future-version/lean/refine/AspisPaymentFrontierStep.lean:45

```lean
theorem frontier_encode_step (a : Array (Array U32 8#usize) 20#usize)
    (bytes : Array U8 688#usize) (i : Usize) (hi : i.val < 20) :
    encode_pool_v1_pair_verified_afterstate_v1_loop.body (frontierIter a i) bytes =
      .ok (.cont (frontierIter a (Usize.wrapping_add i 1#usize),
        frontierPut bytes i.val (a.val[i.val]'(by have := a.property; scalar_tac))))
```

## docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean

### header_PrivateTransfer — docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:7

```lean
theorem header_PrivateTransfer (a : Array U8 216#usize) (magic : Array U8 4#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic
        AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.PrivateTransfer)
```

### header_Withdrawal — docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:17

```lean
theorem header_Withdrawal (a : Array U8 216#usize) (magic : Array U8 4#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.require_header a magic
      AspisX2.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.require_header a magic
        AspisX1.aspis_statement.pool_v1.historical_anchor.PoolV1TransitionKind.Withdrawal)
```

### private_transfer_read_agreement — docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:27

```lean
theorem private_transfer_read_agreement (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 b =
      mapDecoded poolPoolV1PrivateTransferPublicV1 poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_private_transfer_public_v1 b)
```

### withdrawal_read_agreement — docs/research/future-version/lean/refine/AspisPaymentPublicAgreement.lean:91

```lean
theorem withdrawal_read_agreement (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 b =
      mapDecoded poolPoolV1WithdrawalPublicV1 poolPoolV1PaymentStatementFormatError
        (AspisX1.aspis_statement.pool_v1.payment_relation.decode_pool_v1_withdrawal_public_v1 b)
```

## docs/research/future-version/lean/refine/AspisPaymentRegistryJoin.lean

### planned_registry_id — docs/research/future-version/lean/refine/AspisPaymentRegistryJoin.lean:12

```lean
theorem planned_registry_id
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)
    (bytes : alloc.vec.Vec U8) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (h : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan)) :
    ∃ id, solana_pubkey.Pubkey.to_bytes plan.selected_verifier = .ok id ∧
      solana_pubkey.Pubkey.to_bytes verifier_program.key = .ok id ∧
      registryEntryRead registry_accounts id
```

### payment_call_registry_id — docs/research/future-version/lean/refine/AspisPaymentRegistryJoin.lean:94

```lean
theorem payment_call_registry_id {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 R)
    (pool_program : solana_pubkey.Pubkey)
    (master checkpoint lane : solana_account_info.AccountInfo)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (registry_accounts : Slice solana_account_info.AccountInfo)
    (verifier_program proof : solana_account_info.AccountInfo)
    (verifier_checkpoint : Slice solana_account_info.AccountInfo)
    (request : PoolV1PairForestTerminalRequestV1) (current_slot : U64)
    (bytes : alloc.vec.Vec U8) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (runtime runtimeOut : R) (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (hplan : pair_forest_dispatch.plan_pair_forest_terminal_dispatch_with_bytes_v1
      pool_program master checkpoint lane policy registry_accounts verifier_program proof
      verifier_checkpoint request current_slot bytes = .ok (.Ok plan))
    (hcall : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 inst plan proof
      master checkpoint lane registry_accounts verifier_program verifier_checkpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ r0 r1 vc id returnedProgram returnedData nextRuntime,
      Slice.index_usize registry_accounts 0#usize = .ok r0 ∧
      Slice.index_usize registry_accounts 1#usize = .ok r1 ∧
      Slice.index_usize verifier_checkpoint 0#usize = .ok vc ∧
      solana_pubkey.Pubkey.to_bytes plan.selected_verifier = .ok id ∧
      solana_pubkey.Pubkey.to_bytes verifier_program.key = .ok id ∧
      registryIdAt r1 id ∧
      inst.invoke_for_return_data_v1 runtime
        {program_id := plan.selected_verifier,
         accounts := paymentMetas proof master checkpoint lane r0 r1 vc,
         data := plan.request_bytes}
        (paymentInfos proof master checkpoint lane r0 r1 vc verifier_program) =
          .ok (.Ok (some (returnedProgram,returnedData)),nextRuntime)
```

## docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean

### registry_v2_entry_id — docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:33

```lean
theorem registry_v2_entry_id (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1)
    (entry : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (generation : U64) (loader : solana_pubkey.Pubkey) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot = .ok (.Ok auth)) :
    entry.verifier_program = selection.verifier_program
```

### registry_v2_immutable_field — docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:55

```lean
theorem registry_v2_immutable_field (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (selection : registry.VerifierSelectionV1)
    (entry : aspis_statement.pool_v1.verifier_registry.VerifierRegistryEntryV2)
    (generation : U64) (loader : solana_pubkey.Pubkey) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.verifier_selection_from_entry_v2 pool policy selection entry generation loader slot = .ok (.Ok auth)) :
    entry.expected_upgrade_authority = Array.repeat 32#usize 0#u8
```

### registry_v2_read — docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:264

```lean
theorem registry_v2_read
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (selection : registry.VerifierSelectionV1) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.authenticate_verifier_selection_v2 pool policy accounts selection slot = .ok (.Ok auth)) :
    registryEntryRead accounts selection.verifier_program
```

### registry_selection_read — docs/research/future-version/lean/refine/AspisPaymentRegistryRead.lean:280

```lean
theorem registry_selection_read
    (okContract : AspisContracts.CoreOptionResultCombinators.poolResultOk)
    (pool : solana_pubkey.Pubkey)
    (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (selection : registry.VerifierSelectionV1) (slot : U64)
    (auth : registry.AuthenticatedVerifierSelectionV1)
    (h : registry.authenticate_verifier_selection_v1 pool policy accounts selection slot = .ok (.Ok auth)) :
    registryEntryRead accounts selection.verifier_program
```

## docs/research/future-version/lean/refine/AspisPaymentRequestAgreement.lean

### transition_read_agreement — docs/research/future-version/lean/refine/AspisPaymentRequestAgreement.lean:10

```lean
theorem transition_read_agreement (tag : U8) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.transition_kind tag =
    mapDecoded poolPoolV1TransitionKind poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.transition_kind tag)
```

### request_read_agreement — docs/research/future-version/lean/refine/AspisPaymentRequestAgreement.lean:25

```lean
theorem request_read_agreement
    (hn1 : AspisContracts.CoreArraySliceOps.sliceArrayNe)
    (hn2 : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (b : Slice U8) :
    AspisX2.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b =
    mapDecoded poolPoolV1PairForestTerminalRequestV1 poolPoolV1PairForestTerminalFormatErrorV1
      (AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 b)
```

## docs/research/future-version/lean/refine/AspisPaymentResultWire.lean

### result_encode_validated — docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:10

```lean
theorem result_encode_validated (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    validate_result r = .ok (.Ok ())
```

### result_validation_afterstate — docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:24

```lean
theorem result_validation_afterstate (r : PoolV1PairForestTerminalResultV1)
    (h : validate_result r = .ok (.Ok ())) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a)
```

### result_encode_wire — docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:66

```lean
theorem result_encode_wire (r : PoolV1PairForestTerminalResultV1)
    (a : Array U8 688#usize)
    (hv : validate_result r = .ok (.Ok ()))
    (ha : aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a)) :
    encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok (resultWire r a))
```

### result_encode_layout — docs/research/future-version/lean/refine/AspisPaymentResultWire.lean:101

```lean
theorem result_encode_layout (r : PoolV1PairForestTerminalResultV1)
    (b : Array U8 792#usize)
    (h : encode_pool_v1_pair_forest_terminal_result_v1 r = .ok (.Ok b)) :
    ∃ a, aspis_statement.pool_v1.pair_terminal.encode_pool_v1_pair_verified_afterstate_v1
      r.verified_afterstate = .ok (.Ok a) ∧ b = resultWire r a
```

## docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean

### digest_canonical_agreement — docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:7

```lean
theorem digest_canonical_agreement (a : Array U32 8#usize) :
    AspisX2.aspis_statement.pool_v1.payment_relation.digest_is_canonical a =
    AspisX1.aspis_statement.pool_v1.payment_relation.digest_is_canonical a
```

### common_validation_agreement — docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:16

```lean
theorem common_validation_agreement
    (pool deployment : Array U8 32#usize) (sequence : U64)
    (root nullifier : Array U32 8#usize) (asset : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_common
      ⟨pool,deployment,sequence,root,nullifier,asset⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_common
        ⟨pool,deployment,sequence,root,nullifier,asset⟩)
```

### transfer_validation_agreement — docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:35

```lean
theorem transfer_validation_agreement
    (pool deployment : Array U8 32#usize) (sequence : U64)
    (root nullifier recipient change : Array U32 8#usize) (asset : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,recipient,change⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_private_transfer_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,recipient,change⟩)
```

### withdrawal_validation_agreement — docs/research/future-version/lean/refine/AspisPaymentValidationAgreement.lean:54

```lean
theorem withdrawal_validation_agreement
    (pool deployment destination : Array U8 32#usize) (sequence : U64)
    (root nullifier change : Array U32 8#usize) (asset amount : U32) :
    AspisX2.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,amount,destination,change⟩ =
    mapDecoded id poolPoolV1PaymentStatementFormatError
      (AspisX1.aspis_statement.pool_v1.payment_relation.validate_pool_v1_withdrawal_public_v1 ⟨pool,deployment,sequence,root,nullifier,asset,amount,destination,change⟩)
```

## docs/research/future-version/lean/refine/contracts/CoreOptionResultCombinators_poolResultOk.lean
