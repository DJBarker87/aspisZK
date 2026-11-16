# Round 11 exact theorem statements

All are local source/physical boundary results; no whole-handler step is claimed.

### created_or_read_length

AspisPoolTerminalWritePhysical.lean:9; namespace AspisRefine.Pool.

```lean
theorem created_or_read_length
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (account : solana_account_info.AccountInfo) (created : Option Usize) (len : Usize)
    (shortcut : ∀ n, created = some n →
      n.val = (before account.key).copied_data.deref.val.length)
    (h : pair_forest.created_or_account_data_len_v1 created account = .ok (.Ok len)) :
    len.val = (before account.key).copied_data.deref.val.length
```

### terminal_writes_physical

AspisPoolTerminalWritePhysical.lean:41; namespace AspisRefine.Pool.

```lean
theorem terminal_writes_physical
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (shortcut : ∀ account n,
      Slice.index_usize accounts layout.marker_index = .ok account → created = some n →
      n.val = (before account.key).copied_data.deref.val.length)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageWrite laneEnd,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      (∀ key, (terminalWritePost post laneAccount pageAccount markerAccount laneEnd
        verified image pageWrite before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length) ∧
      (∀ key, key ≠ laneAccount.key → key ≠ pageAccount.key → key ≠ markerAccount.key →
        terminalWritePost post laneAccount pageAccount markerAccount laneEnd
          verified image pageWrite before key = before key)
```

### seed_creation_calls

AspisPoolSeedCreationTrace.lean:54; namespace AspisRefine.Pool.

```lean
theorem seed_creation_calls {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (runtime out : R) (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1 inst runtime payer account base
      seed system size owner seeds rent = .ok (.Ok copy,out)) :
    SeedCreationCalls inst payer account base system seed size owner seeds runtime copy out
```

### seed_creation_physical

AspisPoolSeedCreationPhysical.lean:50; namespace AspisRefine.Pool.

```lean
theorem seed_creation_physical
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (before : PhysicalAccountState)
    (runtime out : processor.SolanaPoolCpiRuntimeV1)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey)
    (seeds : Slice (Slice U8)) (rent : solana_rent.Rent) (copy : account_write.AccountCopyV1)
    (h : processor.create_or_allocate_with_seed_copy_with_rent_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime payer account base seed system size owner seeds rent = .ok (.Ok copy,out)) :
    ∃ priorCalls last,
      SeedCreationShape payer account base seed size owner priorCalls last ∧
      (∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer account base system)
        (seedCreationSeeds seeds) call) ∧
      execute last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        1#usize = .ok (.Ok copy) ∧
      priorCalls.length ≤ 2 ∧
      post last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer account base system)
          (seedCreationSeeds seeds)) before) account.key = copy
```

### marker_creation_physical

AspisPoolMarkerCreationPhysical.lean:11; namespace AspisRefine.Pool.

```lean
theorem marker_creation_physical
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (before : PhysicalAccountState)
    (runtime out : processor.SolanaPoolCpiRuntimeV1)
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime program master seeds account payer system planned rent = .ok (.Ok (marker,created),out)) :
    marker = planned ∧
    ((created = none ∧ out = runtime) ∨
      ∃ seed copy priorCalls last,
        SeedCreationShape payer account master seed
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          program priorCalls last ∧
        (∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer account master system)
          (seedCreationSeeds seeds) call) ∧
        execute last (seedCreationInfos payer account master system) (seedCreationSeeds seeds)
          1#usize = .ok (.Ok copy) ∧
        priorCalls.length ≤ 2 ∧
        let after := post last (seedCreationInfos payer account master system) (seedCreationSeeds seeds)
          (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer account master system)
            (seedCreationSeeds seeds)) before)
        after account.key = copy ∧
        created = some aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES ∧
        (∀ n, created = some n → n.val = (after account.key).copied_data.deref.val.length))
```

### seed_trace_frame

AspisPoolSeedCreationFrame.lean:15; namespace AspisRefine.Pool.

```lean
theorem seed_trace_frame
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics) (post : SignedInvocationPostState)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (before : PhysicalAccountState)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (priorCalls : List SeedCpi) (last : solana_instruction.Instruction)
    (shape : SeedCreationShape payer account base seed size owner priorCalls last)
    (success : ∀ call ∈ priorCalls, seedCpiSucceeded (seedCreationInfos payer account base system)
      (seedCreationSeeds seeds) call)
    (copy : account_write.AccountCopyV1)
    (lastCall : execute last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
      1#usize = .ok (.Ok copy)) :
    ∀ key, key ≠ payer.key → key ≠ account.key →
      post last (seedCreationInfos payer account base system) (seedCreationSeeds seeds)
        (priorCalls.foldl (seedCpiPost unsignedPost post (seedCreationInfos payer account base system)
          (seedCreationSeeds seeds)) before) key = before key
```
