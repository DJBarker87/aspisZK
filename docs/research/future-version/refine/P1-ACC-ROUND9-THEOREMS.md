# Round 9 full theorem statements

Statements are source-to-model or local source-helper results, not a final transaction-state refinement.

## terminal_handler_physical_settlement

`AspisPoolHandlerPhysicalSettlement.lean:15`

```lean
theorem terminal_handler_physical_settlement
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute (physicalPostData post before))
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      (masterDirectory (fun key => (before key).copied_data.deref) fallback master.key).identity = inputs.master.identity ∧
      (∀ pub, inputs.request.public = .Withdrawal pub →
        ∃ (p : vault.LegacyWithdrawalTransferPlanV1) (vh : vault.VaultBumpHintsV1)
          (infos : Array solana_account_info.AccountInfo 5#usize)
          (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
          pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
          execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
          AspisPayout.step
            (fixedPoolIds program (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
            (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) id =
            some (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) ∧
          AspisPayout.RowB (payoutPlan p).keys
            (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
            (physicalWorld before) ∧
          AspisPayout.Paid
            (fixedPoolIds program
              (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
            (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)))
```

## terminal_handler_settlement_step

`AspisPoolHandlerStep.lean:15`

```lean
theorem terminal_handler_settlement_step
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (fallback : PoolV1PairForestMasterV1)
    (execute : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute postData)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (host hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime host = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      (masterDirectory preData fallback master.key).identity = inputs.master.identity ∧
      (∀ pub, inputs.request.public = .Withdrawal pub →
        ∃ (p : vault.LegacyWithdrawalTransferPlanV1) (vh : vault.VaultBumpHintsV1)
          (infos : Array solana_account_info.AccountInfo 5#usize)
          (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
          pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
          execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
          AspisPayout.step
            (fixedPoolIds program (fun key => (masterDirectory preData fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (worldOfData preData)
            (fun _ => worldOfData (postData p.instruction (Array.to_slice infos) seeds)) id =
            some (worldOfData (postData p.instruction (Array.to_slice infos) seeds)))
```

## checked_plan_writable

`AspisPoolInstructionFrame.lean:10`

```lean
theorem checked_plan_writable
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (mint vaultKey destination authority : solana_pubkey.Pubkey)
    (amount : U32) (vaultAmount destinationAmount : U64) (decimals bump : U8)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.withdrawal_plan_from_checked_values_v1 mint vaultKey destination authority
      amount vaultAmount destinationAmount decimals bump = .ok (.Ok p)) :
    ∀ key, instructionWritable p.instruction key ↔ key = p.vault ∨ key = p.destination
```

## identity_plan_writable

`AspisPoolInstructionFrame.lean:36`

```lean
theorem identity_plan_writable
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    ∀ key, instructionWritable p.instruction key ↔ key = p.vault ∨ key = p.destination
```

## terminal_load_calls

`AspisPoolLoadedDirectory.lean:9`

```lean
theorem terminal_load_calls
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (inputs : pair_forest.TerminalInputsV1)
    (h : pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs)) :
    ∃ master checkpoint lane requestBytes,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts 1#usize = .ok checkpoint ∧
      Slice.index_usize accounts 2#usize = .ok lane ∧
      pair_forest.decode_terminal_master_box_v1 program master = .ok (.Ok inputs.master) ∧
      pair_forest.decode_terminal_request_box_v1 requestBytes = .ok (.Ok inputs.request) ∧
      pair_forest.validate_pair_forest_request_accounts_v1 program master checkpoint lane
        inputs.master inputs.checkpoint inputs.lane inputs.request = .ok (.Ok ())
```

## masterDirectory_parsed

`AspisPoolLoadedDirectory.lean:40`

```lean
theorem masterDirectory_parsed (data : solana_pubkey.Pubkey → Slice U8)
    (fallback m : PoolV1PairForestMasterV1) (key : solana_pubkey.Pubkey)
    (h : decode_pool_v1_pair_forest_master_v1 (data key) = .ok (.Ok m)) :
    masterDirectory data fallback key = m
```

## terminal_master_data

`AspisPoolLoadedDirectory.lean:52`

```lean
theorem terminal_master_data
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (m : PoolV1PairForestMasterV1)
    (h : pair_forest.decode_terminal_master_box_v1 program account = .ok (.Ok m)) :
    decode_pool_v1_pair_forest_master_v1 (preData account.key) = .ok (.Ok m) ∧
    account.owner = program ∧
    pair_forest.master_address_matches program m account.key = .ok true
```

## worldOfData_at_eq

`AspisPoolPhysicalFrame.lean:12`

```lean
theorem worldOfData_at_eq (before after : solana_pubkey.Pubkey → Slice U8)
    (key : solana_pubkey.Pubkey) (h : after key = before key) :
    worldOfData after key = worldOfData before key
```

## write_data_physical_frame

`AspisPoolPhysicalFrame.lean:29`

```lean
theorem write_data_physical_frame
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hstart : start.val ≤ stop.val) (hsize : stop.val - start.val = bytes.val.length)
    (hstop : stop.val ≤ (before account.key).copied_data.deref.val.length)
    (h : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, key ≠ account.key →
      post account start stop bytes before key = before key ∧
      physicalWorld (post account start stop bytes before) key = physicalWorld before key
```

## cpi_physical_frame

`AspisPoolPhysicalFrame.lean:48`

```lean
theorem cpi_physical_frame
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
    (instruction : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (first second : Usize)
    (v d : account_write.AccountCopyV1) (before : PhysicalAccountState)
    (h : execute instruction infos seeds first second = .ok (.Ok (v,d))) :
    ∀ key, ¬ instructionWritable instruction key →
      post instruction infos seeds before key = before key ∧
      physicalWorld (post instruction infos seeds before) key = physicalWorld before key
```

## identity_settlement_physical_paid

`AspisPoolPhysicalSettlement.lean:17`

```lean
theorem identity_settlement_physical_paid
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
      (physicalPostData post before))
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (planningAccounts accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (amount : U32) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (hp : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program master.key (identity master.key)
      planningAccounts destination amount (some (hints master.key)) = .ok (.Ok p))
    (hs : pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime accounts master start (some p) = .ok (.Ok (),runtimeOut)) :
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize)
      (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
      execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      AspisPayout.step (fixedPoolIds program identity hints)
        (identityWithdrawalRequest program master.key destination identity hints amount)
        (payoutPlan p).keys (physicalWorld before)
        (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) id =
        some (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) ∧
      AspisPayout.RowB (payoutPlan p).keys
        (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
        (physicalWorld before) ∧
      AspisPayout.Paid (fixedPoolIds program identity hints)
        (identityWithdrawalRequest program master.key destination identity hints amount)
        (payoutPlan p).keys (physicalWorld before)
        (physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
```

## terminal_process_physical_settlement

`AspisPoolPublicPhysicalSettlement.lean:10`

```lean
theorem terminal_process_physical_settlement
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (execute : SignedCopyTwoSemantics) (post : SignedInvocationPostState)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute post)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute (physicalPostData post before))
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      (masterDirectory (fun key => (before key).copied_data.deref) fallback master.key).identity = inputs.master.identity ∧
      (∀ pub, inputs.request.public = .Withdrawal pub →
        ∃ (p : vault.LegacyWithdrawalTransferPlanV1) (vh : vault.VaultBumpHintsV1)
          (infos : Array solana_account_info.AccountInfo 5#usize)
          (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
          pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
          execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
          AspisPayout.step
            (fixedPoolIds program (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
            (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) id =
            some (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)) ∧
          AspisPayout.RowB (payoutPlan p).keys
            (fun _ => physicalWorld (post p.instruction (Array.to_slice infos) seeds before))
            (physicalWorld before) ∧
          AspisPayout.Paid
            (fixedPoolIds program
              (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
              (fun _ => vh))
            (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
            (physicalWorld (post p.instruction (Array.to_slice infos) seeds before)))
```

## pool_byte_array_eq_of_ne_false

`AspisPoolTerminalRequestTransport.lean:11`

```lean
theorem pool_byte_array_eq_of_ne_false {n : Usize} (a b : Array U8 n)
    (h : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b = .ok false) : a = b
```

## withdrawal_request_master

`AspisPoolTerminalRequestTransport.lean:30`

```lean
theorem withdrawal_request_master
    (program : solana_pubkey.Pubkey) (ma ca la : solana_account_info.AccountInfo)
    (master : PoolV1PairForestMasterV1) (checkpoint : PoolV1PairForestCheckpointV1)
    (lane : PoolV1PairForestLaneStateV1) (request : PoolV1PairForestTerminalRequestV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (ht : request.public = .Withdrawal pub)
    (h : pair_forest.validate_pair_forest_request_accounts_v1 program ma ca la master checkpoint
      lane request = .ok (.Ok ())) :
    solana_pubkey.Pubkey.to_bytes ma.key = .ok pub.pool ∧
    master.identity.pool = pub.pool ∧ pub.deployment_domain = master.identity.deployment_domain
```

## loaded_request_transport

`AspisPoolTerminalRequestTransport.lean:78`

```lean
theorem loaded_request_transport
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (fallback : PoolV1PairForestMasterV1)
    (program destination : solana_pubkey.Pubkey) (ma ca la : solana_account_info.AccountInfo)
    (master : PoolV1PairForestMasterV1) (checkpoint : PoolV1PairForestCheckpointV1)
    (lane : PoolV1PairForestLaneStateV1) (request : PoolV1PairForestTerminalRequestV1)
    (pub : aspis_statement.pool_v1.payment_relation.PoolV1WithdrawalPublicV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (ht : request.public = .Withdrawal pub)
    (hm : pair_forest.decode_terminal_master_box_v1 program ma = .ok (.Ok master))
    (hv : pair_forest.validate_pair_forest_request_accounts_v1 program ma ca la master checkpoint
      lane request = .ok (.Ok ()))
    (hd : solana_pubkey.Pubkey.new_from_array pub.destination_token_account = .ok destination) :
    terminalWithdrawalRequest ma.key pub = identityWithdrawalRequest program ma.key destination
      (fun key => (masterDirectory preData fallback key).identity) hints pub.amount
```
