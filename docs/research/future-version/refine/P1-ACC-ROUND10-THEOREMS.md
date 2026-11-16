# Round 10 full theorem statements

All statements below are local source helpers, physical interpretation results, or explicitly conditional refinements. No complete physical-handler p2 is claimed.

## borrow_snapshots_agree

`AspisPoolBorrowSnapshotScope.lean:10`

```lean
theorem borrow_snapshots_agree
    (first second : solana_pubkey.Pubkey → Slice U8)
    (firstRead : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes first)
    (secondRead : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes second)
    (account : solana_account_info.AccountInfo) (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8)
    (hb : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release))
    (hd : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes) :
    first account.key = second account.key
```

## fixed_ids_at

`AspisPoolDirectoryScope.lean:20`

```lean
theorem fixed_ids_at
    (program pool : solana_pubkey.Pubkey)
    (identity identity' : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints hints' : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (policy : DirectoryPolicyAt identity identity' hints hints' pool) :
    (fixedPoolIds program identity hints).vaultOf pool =
      (fixedPoolIds program identity' hints').vaultOf pool ∧
    (fixedPoolIds program identity hints).authorityOf pool =
      (fixedPoolIds program identity' hints').authorityOf pool ∧
    (fixedPoolIds program identity hints).mintOf pool =
      (fixedPoolIds program identity' hints').mintOf pool ∧
    (fixedPoolIds program identity hints).deploymentOf pool =
      (fixedPoolIds program identity' hints').deploymentOf pool
```

## identity_plan_shared_model

`AspisPoolDirectoryScope.lean:39`

```lean
theorem identity_plan_shared_model
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program pool destination : solana_pubkey.Pubkey)
    (identity localIdentity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints localHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (policy : DirectoryPolicyAt identity localIdentity hints localHints pool)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (localIdentity pool)
      accounts destination amount (some (localHints pool)) = .ok (.Ok p)) :
    AspisPayout.plan (fixedPoolIds program identity hints)
      (identityWithdrawalRequest program pool destination identity hints amount)
      (payoutPlan p).keys (worldOfData preData) = some (payoutPlan p)
```

## prepare_terminal_creation

`AspisPoolMarkerCreationCalls.lean:9`

```lean
theorem prepare_terminal_creation {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master markerAccount payer system seeds planned,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      Slice.index_usize accounts layout.payer_index = .ok payer ∧
      Slice.index_usize accounts layout.system_program_index = .ok system ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
        markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut)
```

## marker_creation_result

`AspisPoolMarkerCreationCalls.lean:62`

```lean
theorem marker_creation_result {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey)
    (master markerAccount payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
      markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut)) :
    marker = planned ∧
    ((created = none ∧ runtimeOut = runtime) ∨
      ∃ (seed : Str) (copy : account_write.AccountCopyV1),
        processor.create_or_allocate_with_seed_copy_with_rent_v1 inst runtime payer markerAccount
          master seed system aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          program seeds rent = .ok (.Ok copy,runtimeOut) ∧
        created = some (alloc.vec.Vec.len copy.copied_data) ∧
        ∃ preparation,
          nullifier.recheck_pair_forest_nullifier_marker_copy_v1 program markerAccount copy =
            .ok (.Ok preparation) ∧
          core.cmp.PartialEq.ne.trait_default
            nullifier.NullifierMarkerPreparationV1.Insts.CoreCmpPartialEqNullifierMarkerPreparationV1
            preparation .PopulateProgramOwnedZeroed = .ok false)
```

## populate_marker_copy_length

`AspisPoolMarkerCreationCalls.lean:123`

```lean
theorem populate_marker_copy_length
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (copy : account_write.AccountCopyV1)
    (h : nullifier.recheck_pair_forest_nullifier_marker_copy_v1 program account copy =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    alloc.vec.Vec.len copy.copied_data =
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
```

## marker_created_length

`AspisPoolMarkerCreationCalls.lean:179`

```lean
theorem marker_created_length {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (program : solana_pubkey.Pubkey)
    (master markerAccount payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master seeds
      markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut)) :
    marker = planned ∧ ((created = none ∧ runtimeOut = runtime) ∨
      created = some aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES)
```

## token_parse_length

`AspisPoolNonTokenWrites.lean:8`

```lean
theorem token_parse_length (bytes : Slice U8) (token : vault.LegacyTokenAccountV1)
    (h : vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)) :
    bytes.val.length = 165
```

## physicalWorld_non_token

`AspisPoolNonTokenWrites.lean:19`

```lean
theorem physicalWorld_non_token (before : PhysicalAccountState) (key : solana_pubkey.Pubkey)
    (h : (before key).copied_data.deref.val.length ≠ 165) :
    physicalWorld before key = none
```

## checked_write_world

`AspisPoolNonTokenWrites.lean:31`

```lean
theorem checked_write_world
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (nonToken : len.val ≠ 165)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    physicalWorld (post account start stop bytes before) = physicalWorld before
```

## root_page_world

`AspisPoolNonTokenWrites.lean:52`

```lean
theorem root_page_world
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (write : pair_forest.RootPageWriteV1)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (nonToken : len.val ≠ 165)
    (fit : pair_forest.root_page_write_fits_v1 write len = .ok true)
    (h : pair_forest.write_root_page_v1 account write = .ok (.Ok ())) :
    physicalWorld (rootPagePost post account write before) = physicalWorld before
```

## root_prefix_sizes

`AspisPoolRootWritePhysical.lean:26`

```lean
theorem root_prefix_sizes :
    history.ROOT_PAGE_ONE_ROOT_PREFIX_BYTES = .ok 96#usize ∧
    history.ROOT_PAGE_TWO_ROOT_PREFIX_BYTES = .ok 128#usize
```

## root_page_physical

`AspisPoolRootWritePhysical.lean:38`

```lean
theorem root_page_physical
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (write : pair_forest.RootPageWriteV1)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.root_page_write_fits_v1 write len = .ok true)
    (h : pair_forest.write_root_page_v1 account write = .ok (.Ok ())) :
    (∀ key, (rootPagePost post account write before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, key ≠ account.key → rootPagePost post account write before key = before key)
```

## verifier_runtime_physical

`AspisPoolVerifierPhysical.lean:12`

```lean
theorem verifier_runtime_physical
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (post : InvocationPostState)
    (frame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) post)
    (metasContract : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo)
    (verifier : solana_account_info.AccountInfo)
    (verifierCheckpoint : Slice solana_account_info.AccountInfo)
    (runtime runtimeOut : pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1)
    (authenticated : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1
      pair_forest_dispatch.SolanaPairForestVerifierRuntimeV1.Insts.Aspis_poolPair_forest_dispatchPairForestVerifierRuntimeV1
      plan proof master checkpoint lane registry verifier verifierCheckpoint runtime =
        .ok (.Ok authenticated,runtimeOut)) :
    ∃ metas infos returned,
      verifierInvocation VerifierAccepts response
        {program_id
```

## readonly_dispatch_physical

`AspisPoolVerifierPhysical.lean:75`

```lean
theorem readonly_dispatch_physical
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (post : InvocationPostState)
    (frame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) post)
    (metaContract : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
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
      verifierInvocation VerifierAccepts response
        {program_id
```

## terminal_verifier_physical

`AspisPoolVerifierPhysical.lean:126`

```lean
theorem terminal_verifier_physical
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (hboundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (post : InvocationPostState)
    (frame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) post)
    (metaContract : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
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
      verifierInvocation VerifierAccepts response
        {program_id
```

## runtime_acceptance_readonly

`AspisPoolVerifierReadonly.lean:10`

```lean
theorem runtime_acceptance_readonly {R : Type}
    (metaContract : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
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

## write_range_checked

`AspisPoolWriteRanges.lean:9`

```lean
theorem write_range_checked (len start stop size : Usize)
    (h : pair_forest.write_range_fits_v1 len start stop size = .ok true) :
    start.val ≤ stop.val ∧ stop.val - start.val = size.val ∧ stop.val ≤ len.val
```

## write_data_lengths

`AspisPoolWriteRanges.lean:35`

```lean
theorem write_data_lengths
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hs : start.val ≤ stop.val) (hz : stop.val - start.val = bytes.val.length)
    (he : stop.val ≤ (before account.key).copied_data.deref.val.length)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, (post account start stop bytes before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length
```

## checked_write_physical

`AspisPoolWriteRanges.lean:56`

```lean
theorem checked_write_physical
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    (∀ key, (post account start stop bytes before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, key ≠ account.key →
      post account start stop bytes before key = before key ∧
      physicalWorld (post account start stop bytes before) key = physicalWorld before key)
```

## account_data_length

`AspisPoolWriteSourceChecks.lean:9`

```lean
theorem account_data_length
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (account : solana_account_info.AccountInfo) (len : Usize)
    (h : pair_forest.account_data_len_v1 account = .ok (.Ok len)) :
    len.val = (before account.key).copied_data.deref.val.length
```

## terminal_write_checked_calls

`AspisPoolWriteSourceChecks.lean:30`

```lean
theorem terminal_write_checked_calls
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageWrite laneEnd laneLen pageLen markerLen,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      pair_forest.account_data_len_v1 laneAccount = .ok (.Ok laneLen) ∧
      pair_forest.account_data_len_v1 pageAccount = .ok (.Ok pageLen) ∧
      pair_forest.created_or_account_data_len_v1 created markerAccount = .ok (.Ok markerLen) ∧
      pair_forest.write_range_fits_v1 laneLen 0#usize laneEnd
        (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 pageWrite pageLen = .ok true ∧
      pair_forest.write_range_fits_v1 markerLen 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Slice.len (Array.to_slice image)) = .ok true ∧
      account_write.write_account_data_v1 laneAccount 0#usize laneEnd
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pageAccount pageWrite = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 markerAccount 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ())
```
