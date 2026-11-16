# Round 7 theorem statements
These are source statements, not names-only closure claims. All inputs and hypotheses are explicit. Definitions used by the statements follow in the same files.

docs/research/future-version/lean/refine/AspisPoolPaymentBridge.lean:13
```lean
theorem planned_settlement_payment {R : Type}
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (common : PoolV1PairForestTerminalCommonV1) (statement : PoolV1PairForestTerminalStatementV1)
    (hp : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount inputs.master
      inputs.request layout.token_start inputs.hints = .ok (.Ok (some p)))
    (hs : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts masterAccount
      layout.token_start (some p) = .ok (.Ok (),runtimeOut))
    (hstatement : terminalStatement common inputs.request.public = .ok statement) :
    ∃ pub tokens infos back seeds v d vs ds,
      inputs.request.public = .Withdrawal pub ∧ statement = .Withdrawal common pub ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
      p.amount.val = pub.amount.val ∧ 0 < p.amount.val ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
      inst.invoke_signed_copy_two_v1 runtime p.instruction (Array.to_slice infos) seeds
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.parse_legacy_token_account_v1 v.copied_data.deref = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d.copied_data.deref = .ok (.Ok ds) ∧
      vs.amount.val + pub.amount.val = p.vault_before.val ∧
      ds.amount.val = p.destination_before.val + pub.amount.val ∧
      vs.mint = p.mint ∧ ds.mint = p.mint ∧ vs.authority = p.authority
```

docs/research/future-version/lean/refine/AspisPoolPaymentBridge.lean:55
```lean
theorem terminal_settlement_bridge {R : Type}
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan created runtime1 runtime2 verified master image
      b selected metas infos sent returned common statement,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      VerifierAccepts {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok image ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
      (∀ p, plan = some p → ∃ pub,
        statement = .Withdrawal common pub ∧
        solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
        p.amount.val = pub.amount.val ∧
        ∃ (tokens : Slice solana_account_info.AccountInfo)
          (vs ds : Slice U8 × vault.LegacyTokenAccountV1),
          vault.parse_legacy_token_account_v1 vs.1 = .ok (.Ok vs.2) ∧
          vault.parse_legacy_token_account_v1 ds.1 = .ok (.Ok ds.2) ∧
          vs.2.amount.val + pub.amount.val = p.vault_before.val ∧
          ds.2.amount.val = p.destination_before.val + pub.amount.val ∧
          vault.validate_exact_withdrawal_delta_v1 tokens p vs.1 ds.1 = .ok (.Ok ()))
```

docs/research/future-version/lean/refine/AspisPoolPlannedPayment.lean:9
```lean
theorem withdrawal_plan_present (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1)
    (ht : request.public = .Withdrawal pub)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok plan)) : ∃ p, plan = some p
```

docs/research/future-version/lean/refine/AspisPoolPlannedPayment.lean:32
```lean
theorem planned_payment_fields
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok (some p))) :
    ∃ pub,
      request.public = .Withdrawal pub ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok p.destination ∧
      p.amount.val = pub.amount.val ∧ 0 < p.amount.val ∧
      p.vault_after.val + p.amount.val = p.vault_before.val ∧
      p.destination_after.val = p.destination_before.val + p.amount.val
```

docs/research/future-version/lean/refine/AspisPoolSettlementPath.lean:9
```lean
theorem terminal_handler_calls {R H : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (hostInst : pair_forest.PairForestTerminalHostV1 H)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : R) (host hostOut : H)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1 inst hostInst program accounts
      data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs layout marker plan created runtime1 runtime2 host1 verified master markerImage,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
        .ok (.Ok (layout,marker,plan,created),runtime1) ∧
      pair_forest.verify_terminal_v1 hostInst program accounts inputs layout slot host =
        .ok (.Ok verified,host1) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.settle_terminal_withdrawal_v1 inst runtime1 accounts master layout.token_start plan =
        .ok (.Ok (),runtime2) ∧
      nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker marker = .ok markerImage ∧
      pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified markerImage created =
        .ok (.Ok ())
```

docs/research/future-version/lean/refine/AspisPoolSettlementPath.lean:36
```lean
theorem prepare_terminal_plan {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master,
      Slice.index_usize accounts 0#usize = .ok master ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan)
```

docs/research/future-version/lean/refine/AspisPoolSettlementPath.lean:81
```lean
theorem terminal_write_boundaries
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageWrite laneEnd,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      account_write.write_account_data_v1 laneAccount 0#usize laneEnd
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pageAccount pageWrite = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 markerAccount 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ())
```

docs/research/future-version/lean/refine/AspisPoolSettlementPath.lean:104
```lean
theorem terminal_process_call {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (h : pair_forest.process_pair_forest_terminal_v1 inst program accounts data slot rent runtime =
      .ok (.Ok (),runtimeOut)) :
    ∃ hostOut, pair_forest.process_pair_forest_terminal_with_host_v1 inst
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime () = .ok (.Ok (),runtimeOut,hostOut)
```

docs/research/future-version/lean/refine/AspisPoolTerminalPlan.lean:10
```lean
theorem transfer_plan_none (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1PrivateTransferPublicV1)
    (ht : request.public = .PrivateTransfer pub) :
    pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok none)
```

docs/research/future-version/lean/refine/AspisPoolTerminalPlan.lean:24
```lean
theorem terminal_plan_calls (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : PoolV1PairForestTerminalRequestV1) (start : Usize)
    (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints =
      .ok (.Ok (some p))) :
    (Usize.wrapping_add start 5#usize).val = start.val + 5 ∧
    ∃ pub tokens destination vaultHints,
      request.public = .Withdrawal pub ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokens ∧
      solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination ∧
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault hints = .ok vaultHints ∧
      vault.plan_legacy_withdrawal_transfer_from_identity_v1 program masterAccount.key master.identity
        tokens destination pub.amount (some vaultHints) = .ok (.Ok p)
```

docs/research/future-version/lean/refine/AspisPoolVerifierPredicate.lean:27
```lean
theorem verifierInvocation_accepts (VerifierAccepts : VerifierAcceptance)
    (response : InvocationSemantics) (instruction : solana_instruction.Instruction)
    (accounts : Slice solana_account_info.AccountInfo) (initial returned : InvocationReturnData)
    (h : verifierInvocation VerifierAccepts response instruction accounts initial = .ok (.Ok returned)) :
    VerifierAccepts instruction accounts returned
```

docs/research/future-version/lean/refine/AspisPoolVerifierPredicate.lean:50
```lean
theorem terminal_verifier_accepts
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (verified : pair_forest.TerminalVerifiedV1)
    (h : pair_forest.verify_terminal_v1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts inputs layout slot host = .ok (.Ok verified,hostOut)) :
    ∃ b selected metas infos sent returned common statement,
      payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
      payoutDecode b = some (requestPayout inputs.request) ∧
      sent.slice.val = b.val ∧
      VerifierAccepts {program_id := selected,accounts := metas,data := sent}
        infos (some (selected,returned)) ∧
      terminalStatement common inputs.request.public = .ok statement ∧
      aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
        statement verified.authenticated.value = .ok (.Ok ())
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalAccounts.lean:7
```lean
theorem key_ne_of_eq_false
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq) (a b : solana_pubkey.Pubkey)
    (h : solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq a b = .ok false) : a ≠ b
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalAccounts.lean:16
```lean
theorem withdrawal_five_values
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (five : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_five_withdrawal_accounts accounts = .ok (.Ok five,back)) :
    ∃ m v d a t,
      Slice.index_usize accounts 0#usize = .ok m ∧
      Slice.index_usize accounts 1#usize = .ok v ∧
      Slice.index_usize accounts 2#usize = .ok d ∧
      Slice.index_usize accounts 3#usize = .ok a ∧
      Slice.index_usize accounts 4#usize = .ok t ∧
      five = Array.make 5#usize [m,v,d,a,t] ∧ v.key ≠ d.key
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalAuthority.lean:6
```lean
theorem withdrawal_authority_key
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program pool key owner authority : solana_pubkey.Pubkey)
    (executable signer writable empty : Bool) (hints : Option vault.VaultBumpHintsV1)
    (bump : U8)
    (h : vault.withdrawal_vault_authority_v1 program pool key owner executable signer writable empty
      hints = .ok (.Ok (authority,bump))) : authority = key
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalDelta.lean:9
```lean
theorem key_eq_of_ne_false (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (a b : solana_pubkey.Pubkey)
    (h : core.cmp.PartialEq.ne.trait_default
      solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey a b = .ok false) : a = b
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalDelta.lean:21
```lean
theorem exact_delta_values
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    ∃ vs ds,
      vault.parse_legacy_token_account_v1 v = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d = .ok (.Ok ds) ∧
      vs.mint = p.mint ∧ ds.mint = p.mint ∧ vs.authority = p.authority ∧
      vs.amount = p.vault_after ∧ ds.amount = p.destination_after
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalIdentity.lean:44
```lean
theorem identity_plan_calls
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    amount ≠ 0#u32 ∧ p.destination = destination ∧ p.amount.val = amount.val ∧
    ∃ (mintKey vaultKey authorityKey expectedMint expectedAuthority : solana_pubkey.Pubkey)
      (bump decimals : U8)
      (v d : vault.LegacyTokenAccountV1) (vb db : Slice U8),
      solana_pubkey.Pubkey.new_from_array identity.asset_mint = .ok expectedMint ∧
      mintKey = expectedMint ∧ v.mint = expectedMint ∧ d.mint = expectedMint ∧
      v.authority = expectedAuthority ∧
      vault.withdrawal_vault_address_ok_v1 program pool vaultKey hints = .ok true ∧
      vault.parse_legacy_token_account_v1 vb = .ok (.Ok v) ∧
      vault.parse_legacy_token_account_v1 db = .ok (.Ok d) ∧
      vault.withdrawal_plan_from_checked_values_v1 mintKey vaultKey destination authorityKey
        amount v.amount d.amount decimals bump = .ok (.Ok p)
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalInfos.lean:10
```lean
theorem withdrawal_infos_order
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (accounts : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_withdrawal_transfer_account_infos_v1 accounts = .ok (.Ok infos,back)) :
    ∃ mint vaultAccount destination authority program,
      Slice.index_usize accounts 0#usize = .ok mint ∧
      Slice.index_usize accounts 1#usize = .ok vaultAccount ∧
      Slice.index_usize accounts 2#usize = .ok destination ∧
      Slice.index_usize accounts 3#usize = .ok authority ∧
      Slice.index_usize accounts 4#usize = .ok program ∧
      infos = Array.make 5#usize [vaultAccount,mint,destination,authority,program]
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalModel.lean:11
```lean
theorem delta_keys_distinct
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    p.vault ≠ p.destination
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalModel.lean:51
```lean
theorem delta_refines_model
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (background : AspisPayout.World solana_pubkey.Pubkey)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    ∃ vs ds,
      vault.parse_legacy_token_account_v1 v = .ok (.Ok vs) ∧
      vault.parse_legacy_token_account_v1 d = .ok (.Ok ds) ∧
      AspisPayout.DeltaOk (payoutPlan p) (twoTokenView p (tokenView vs) (tokenView ds) background)
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalPlan.lean:12
```lean
theorem checked_plan_values
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (before destBefore : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount before destBefore decimals bump = .ok (.Ok p)) :
    p.mint = mint ∧ p.vault = vaultKey ∧ p.destination = destination ∧
    p.authority = authority ∧ p.amount.val = amount.val ∧
    p.vault_before = before ∧ p.destination_before = destBefore ∧
    p.vault_after.val + amount.val = before.val ∧
    p.destination_after.val = destBefore.val + amount.val
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalSettle.lean:11
```lean
theorem settle_withdrawal_calls {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master start (some p) =
      .ok (.Ok (),runtimeOut)) :
    (Usize.wrapping_add start 5#usize).val = start.val + 5 ∧
    ∃ tokenAccounts infos back seeds v d,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokenAccounts ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokenAccounts = .ok (.Ok infos,back) ∧
      inst.invoke_signed_copy_two_v1 runtime p.instruction (Array.to_slice infos) seeds
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.validate_exact_withdrawal_delta_v1 tokenAccounts p
        v.copied_data.deref d.copied_data.deref = .ok (.Ok ())
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalSettle.lean:58
```lean
theorem solana_signed_copy_two
    (executeAndCopy : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (runtime : processor.SolanaPoolCpiRuntimeV1)
    (instruction : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize) :
    processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1.invoke_signed_copy_two_v1
      runtime instruction infos seeds first second =
      (do let result ← executeAndCopy instruction infos seeds first second
          Result.ok (result,runtime))
```

docs/research/future-version/lean/refine/AspisPoolWithdrawalSettle.lean:74
```lean
theorem settle_solana_boundary
    (executeAndCopy : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1 runtime accounts master
      start (some p) = .ok (.Ok (),runtimeOut)) :
    ∃ tokens infos back seeds v d,
      vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back) ∧
      executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      vault.validate_exact_withdrawal_delta_v1 tokens p v.copied_data.deref d.copied_data.deref =
        .ok (.Ok ())
```

docs/research/future-version/lean/refine/AspisAdapterRuntimeE1d.lean:54
```lean
theorem stage2_e1d
    (cellBytes : alloc.rc.Rc (core.cell.RefCell (Slice U8)) → Slice U8)
    (refBytes : core.cell.Ref (Slice U8) → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.tryBorrowData AspisContracts.S2TrustedSdkBorrow.S2Entry.domain cellBytes refBytes)
    (deref : AspisContracts.S2TrustedSdkBorrow.refDeref refBytes)
    (eqContract : AspisContracts.SdkTypeModels.pubkeyEq)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entry : ∀ i a, Slice.index_usize accounts i = .ok a → AspisContracts.S2TrustedSdkBorrow.S2Entry.domain a)
    (data : Slice U8) (bytes : Array U8 792#usize)
    (h : r1_pool_adapter.owned.stage2 program accounts data = .ok (.Ok bytes)) :
    ∃ owned current v pub proofSlice rawMaster master poolId,
      r1_pool_adapter.owned.stage2_owned program owned data current = .ok (.Ok bytes) ∧
      r1_pool_adapter.owned.validate_asq8 program owned data current = .ok (.Ok v) ∧
      PoolV1PairForestTerminalStatementV1.semantic_public v.statement = .ok pub ∧
      aspis_r1_cost_probe.verifier.candidate.one_tx.verify_unobserved
        SolanaDigest.Insts.Aspis_coreDigestDigest32 pub proofSlice () = .ok (.Ok ()) ∧
      Slice.index_usize accounts 1#usize = .ok rawMaster ∧
      decode_pool_v1_pair_forest_master_v1 (cellBytes rawMaster.data) = .ok (.Ok master) ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.key = .ok (semanticPayout pub).pool ∧
      master.identity.pool = (semanticPayout pub).pool ∧
      (semanticPayout pub).deployment = master.identity.deployment_domain ∧
      r1_pool_adapter.pool_program_id = .ok poolId ∧
      solana_pubkey.Pubkey.to_bytes rawMaster.owner = .ok poolId
```
