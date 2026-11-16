# Round 12 exact source declarations

Compiler statements for public theorems are also in ROUND12-STATEMENTS.txt.
The following includes private helper theorem signatures, copied without changing statements.

## range_account_index — AspisPoolRangeAccountKeys.lean:9

```lean
theorem range_account_index
    (accounts tokens : Slice solana_account_info.AccountInfo) (start stop i : Usize)
    (a : solana_account_info.AccountInfo)
    (hr : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      solana_account_info.AccountInfo) accounts {start := start, «end» := stop} = .ok tokens)
    (hi : Slice.index_usize tokens i = .ok a) :
    (Usize.wrapping_add start i).val = start.val + i.val ∧
    Slice.index_usize accounts (Usize.wrapping_add start i) = .ok a
```

## prepare_terminal_creation_exact — AspisPoolHandlerExactCalls.lean:19

```lean
theorem prepare_terminal_creation_exact {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ master markerAccount payer system planned,
      Slice.index_usize accounts 0#usize = .ok master ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      Slice.index_usize accounts layout.payer_index = .ok payer ∧
      Slice.index_usize accounts layout.system_program_index = .ok system ∧
      pair_forest.plan_terminal_withdrawal_v1 program accounts master inputs.master inputs.request
        layout.token_start inputs.hints = .ok (.Ok plan) ∧
      processor.create_pair_forest_nullifier_marker_if_needed_v1 inst runtime program master (terminalMarkerSeeds inputs)
        markerAccount payer system planned rent = .ok (.Ok (marker,created),runtimeOut)
```

## settle_withdrawal_calls_exact — AspisPoolHandlerExactCalls.lean:70

```lean
theorem settle_withdrawal_calls_exact {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (runtime runtimeOut : R)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1 inst runtime accounts master start (some p) =
      .ok (.Ok (),runtimeOut)) :
    (Usize.wrapping_add start 5#usize).val = start.val + 5 ∧
    ∃ tokenAccounts infos back poolBytes v d,
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        solana_account_info.AccountInfo) accounts
        {start := start, «end» := Usize.wrapping_add start 5#usize} = .ok tokenAccounts ∧
      vault.exact_withdrawal_transfer_account_infos_v1 tokenAccounts = .ok (.Ok infos,back) ∧
      solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok poolBytes ∧
      inst.invoke_signed_copy_two_v1 runtime p.instruction (Array.to_slice infos) (terminalSettlementSeeds poolBytes p)
        0#usize 2#usize = .ok (.Ok (v,d),runtimeOut) ∧
      vault.validate_exact_withdrawal_delta_v1 tokenAccounts p
        v.copied_data.deref d.copied_data.deref = .ok (.Ok ())
```

## write_trace_apply — AspisPoolWriteTraceApply.lean:9

```lean
theorem write_trace_apply
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (la pa ma : solana_account_info.AccountInfo)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (pw : pair_forest.RootPageWriteV1) (le ll pl ml : Usize)
    (hl : ll.val = (before la.key).copied_data.deref.val.length)
    (hp : pl.val = (before pa.key).copied_data.deref.val.length)
    (hm : ml.val = (before ma.key).copied_data.deref.val.length)
    (fl : pair_forest.write_range_fits_v1 ll 0#usize le
      (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true)
    (fp : pair_forest.root_page_write_fits_v1 pw pl = .ok true)
    (fm : pair_forest.write_range_fits_v1 ml 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Slice.len (Array.to_slice image)) = .ok true)
    (wl : account_write.write_account_data_v1 la 0#usize le
      (Array.to_slice verified.next_lane_image) = .ok (.Ok ()))
    (wp : pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()))
    (wm : account_write.write_account_data_v1 ma 0#usize
      aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
      (Array.to_slice image) = .ok (.Ok ())) :
    (∀ key, (terminalWritePost post la pa ma le verified image pw before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, key ≠ la.key → key ≠ pa.key → key ≠ ma.key →
      terminalWritePost post la pa ma le verified image pw before key = before key)
```

## marker_stage_thread — AspisPoolMarkerStage.lean:28

```lean
theorem marker_stage_thread
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute post)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (before : PhysicalAccountState)
    (runtime out : processor.SolanaPoolCpiRuntimeV1) (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime program master seeds account payer system planned rent = .ok (.Ok (marker,created),out)) :
    ∃ after,
      MarkerStage execute post unsignedPost program master account payer system seeds created before after ∧
      (∀ key, key ≠ payer.key → key ≠ account.key → after key = before key) ∧
      (∀ n, created = some n → n.val = (after account.key).copied_data.deref.val.length) ∧
      (created = none → after = before)
```

## key_or_zero_read — AspisPoolAccountDisjoint.lean:17

```lean
private theorem key_or_zero_read (accounts : Slice solana_account_info.AccountInfo)
    (i : Usize) (a : solana_account_info.AccountInfo) (key : solana_pubkey.Pubkey)
    (h : processor.account_key_or_zero accounts i = .ok key)
    (ha : Slice.index_usize accounts i = .ok a) : key = a.key
```

## unique_accounts_disjoint — AspisPoolAccountDisjoint.lean:29

```lean
theorem unique_accounts_disjoint
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (h : processor.require_unique_accounts accounts = .ok (.Ok ())) :
    ∀ (i j : Usize) (a b : solana_account_info.AccountInfo), i ≠ j →
      Slice.index_usize accounts i = .ok a → Slice.index_usize accounts j = .ok b →
      a.key ≠ b.key
```

## layout_prefix_token_disjoint — AspisPoolWriteKeyDisjoint.lean:9

```lean
theorem layout_prefix_token_disjoint
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts tokens : Slice solana_account_info.AccountInfo)
    (start stop : Usize) (v d : solana_account_info.AccountInfo)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (range : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      solana_account_info.AccountInfo) accounts {start := start, «end» := stop} = .ok tokens)
    (hv : Slice.index_usize tokens 1#usize = .ok v)
    (hd : Slice.index_usize tokens 2#usize = .ok d) :
    ∀ i a, i.val < start.val → Slice.index_usize accounts i = .ok a →
      a.key ≠ v.key ∧ a.key ≠ d.key
```

## terminal_page_index_source — AspisPoolWriteKeyDisjoint.lean:31

```lean
theorem terminal_page_index_source
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (hl : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hints = .ok (.Ok layout))
    (key : solana_pubkey.Pubkey)
    (afterstate : aspis_statement.pool_v1.pair_terminal.PoolV1PairVerifiedAfterstateV1)
    (pageIndex : Usize) (pageWrite : pair_forest.RootPageWriteV1) (pageError : error.PoolV1ProgramError)
    (h : pair_forest.terminal_page_write_v1 layout.page key lane.tree.root afterstate =
      .ok (pageIndex,pageWrite,pageError)) :
    (pageIndex.val = 3 ∨ pageIndex.val = 4) ∧ pageIndex.val < layout.marker_index.val
```

## terminal_handler_final_step — AspisPoolWholeHandlerStep.lean:21

```lean
theorem terminal_handler_final_step
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (sharedIdentity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (createExecute : SignedCopyOneSemantics) (createPost : SignedInvocationPostState)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierPost : InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifierPost)
    (execute : SignedCopyTwoSemantics) (settlementPost : SignedInvocationPostState)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : ∀ state, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
      (physicalPostData settlementPost state))
    (frame : AspisContracts.RuntimeCpi.poolFrame execute settlementPost)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (hostOut : pair_forest.SolanaPairForestTerminalHostV1)
    (directoryPolicy : ∀ inputs master vh,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
      Slice.index_usize accounts 0#usize = .ok master →
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      DirectoryPolicyAt sharedIdentity
        (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (h : pair_forest.process_pair_forest_terminal_with_host_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
      program accounts data slot rent runtime () = .ok (.Ok (),runtimeOut,hostOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ∀ pub, inputs.request.public = .Withdrawal pub →
      ∃ p vh layout ready created rt1 rt2 verified image markerAccount payer system markerSeeds planned
        afterMarker b selected vm vi sent returned common statement,
      ∃ (infos : Array solana_account_info.AccountInfo 5#usize), ∃ seeds v d la pa pw le settleTokens back poolBytes,
        pair_forest.prepare_terminal_marker_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program accounts inputs rent runtime = .ok (.Ok (layout,ready,some p,created),rt1) ∧
        pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
        processor.create_pair_forest_nullifier_marker_if_needed_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          runtime program master markerSeeds markerAccount payer system planned rent =
            .ok (.Ok (ready,created),rt1) ∧
        markerSeeds = terminalMarkerSeeds inputs ∧
        Slice.index_usize accounts layout.payer_index = .ok payer ∧
        Slice.index_usize accounts layout.system_program_index = .ok system ∧
        MarkerStage createExecute createPost unsignedPost program master markerAccount payer system
          markerSeeds created before afterMarker ∧
        payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
        payoutDecode b = some (requestPayout inputs.request) ∧ sent.slice.val = b.val ∧
        VerifierAccepts {program_id := selected, accounts := vm, data := sent} vi
          (some (selected,returned)) ∧
        verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker = afterMarker ∧
        terminalStatement common inputs.request.public = .ok statement ∧
        aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
          statement verified.authenticated.value = .ok (.Ok ()) ∧
        pair_forest.verify_terminal_v1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          program accounts inputs layout slot () = .ok (.Ok verified,()) ∧
        pair_forest.settle_terminal_withdrawal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          rt1 accounts master layout.token_start (some p) = .ok (.Ok (),rt2) ∧
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
          solana_account_info.AccountInfo) accounts
          {start := layout.token_start, «end» := Usize.wrapping_add layout.token_start 5#usize} = .ok settleTokens ∧
        vault.exact_withdrawal_transfer_account_infos_v1 settleTokens = .ok (.Ok infos,back) ∧
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok poolBytes ∧
        seeds = terminalSettlementSeeds poolBytes p ∧
        execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
        nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
        pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
        Slice.index_usize accounts 2#usize = .ok la ∧
        (∃ pi pe, Slice.index_usize accounts pi = .ok pa ∧ (pi.val = 3 ∨ pi.val = 4) ∧
          pair_forest.terminal_page_write_v1 layout.page la.key inputs.lane.tree.root
            verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe)) ∧
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok le ∧
        account_write.write_account_data_v1 la 0#usize le (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
        pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()) ∧
        account_write.write_account_data_v1 markerAccount 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice image) = .ok (.Ok ()) ∧
        Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
        let preCpi := verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker
        let afterSettlement := settlementPost p.instruction (Array.to_slice infos) seeds preCpi
        let final := terminalWritePost writePost la pa markerAccount le verified image pw afterSettlement
        preCpi p.vault = before p.vault ∧ preCpi p.destination = before p.destination ∧
        (∀ n, created = some n → n.val = (afterSettlement markerAccount.key).copied_data.deref.val.length) ∧
        (∀ key, key ≠ la.key → key ≠ pa.key → key ≠ markerAccount.key → final key = afterSettlement key) ∧
        AspisPayout.step (fixedPoolIds program sharedIdentity sharedHints)
          (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
          (fun _ => physicalWorld final) id = some (physicalWorld final)
```

## terminal_process_final_step — AspisPoolWholeProcessStep.lean:10

```lean
theorem terminal_process_final_step
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keyBytes : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (neContract : AspisContracts.CoreArraySliceOps.poolSliceArrayNe)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (fallback : PoolV1PairForestMasterV1)
    (sharedIdentity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (sharedHints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (createExecute : SignedCopyOneSemantics) (createPost : SignedInvocationPostState)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute createPost)
    (unsignedPost : solana_instruction.Instruction → Slice solana_account_info.AccountInfo →
      PhysicalAccountState → PhysicalAccountState)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame createPost)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute createPost)
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierPost : InvocationPostState)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifierPost)
    (execute : SignedCopyTwoSemantics) (settlementPost : SignedInvocationPostState)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (visibility : ∀ state, AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData execute
      (physicalPostData settlementPost state))
    (frame : AspisContracts.RuntimeCpi.poolFrame execute settlementPost)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (directoryPolicy : ∀ inputs master vh,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
      Slice.index_usize accounts 0#usize = .ok master →
      pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh →
      DirectoryPolicyAt sharedIdentity
        (fun key => (masterDirectory (fun key => (before key).copied_data.deref) fallback key).identity)
        sharedHints (fun _ => vh) master.key)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs master,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      Slice.index_usize accounts 0#usize = .ok master ∧
      ∀ pub, inputs.request.public = .Withdrawal pub →
      ∃ p vh layout ready created rt1 rt2 verified image markerAccount payer system markerSeeds planned
        afterMarker b selected vm vi sent returned common statement,
      ∃ (infos : Array solana_account_info.AccountInfo 5#usize), ∃ seeds v d la pa pw le settleTokens back poolBytes,
        pair_forest.prepare_terminal_marker_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          program accounts inputs rent runtime = .ok (.Ok (layout,ready,some p,created),rt1) ∧
        pair_forest.PoolV1PairForestTerminalBumpHintsV1.vault inputs.hints = .ok vh ∧
        processor.create_pair_forest_nullifier_marker_if_needed_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          runtime program master markerSeeds markerAccount payer system planned rent =
            .ok (.Ok (ready,created),rt1) ∧
        markerSeeds = terminalMarkerSeeds inputs ∧
        Slice.index_usize accounts layout.payer_index = .ok payer ∧
        Slice.index_usize accounts layout.system_program_index = .ok system ∧
        MarkerStage createExecute createPost unsignedPost program master markerAccount payer system
          markerSeeds created before afterMarker ∧
        payoutEncode inputs.request (requestPayout inputs.request) = some b ∧
        payoutDecode b = some (requestPayout inputs.request) ∧ sent.slice.val = b.val ∧
        VerifierAccepts {program_id := selected, accounts := vm, data := sent} vi
          (some (selected,returned)) ∧
        verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker = afterMarker ∧
        terminalStatement common inputs.request.public = .ok statement ∧
        aspis_statement.pool_v1.pair_forest_terminal.validate_pool_v1_pair_forest_terminal_result_against_statement_v1
          statement verified.authenticated.value = .ok (.Ok ()) ∧
        pair_forest.verify_terminal_v1
          pair_forest.SolanaPairForestTerminalHostV1.Insts.Aspis_poolPair_forestPairForestTerminalHostV1
          program accounts inputs layout slot () = .ok (.Ok verified,()) ∧
        pair_forest.settle_terminal_withdrawal_v1
          processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
          rt1 accounts master layout.token_start (some p) = .ok (.Ok (),rt2) ∧
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
          solana_account_info.AccountInfo) accounts
          {start := layout.token_start, «end» := Usize.wrapping_add layout.token_start 5#usize} = .ok settleTokens ∧
        vault.exact_withdrawal_transfer_account_infos_v1 settleTokens = .ok (.Ok infos,back) ∧
        solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref master.key = .ok poolBytes ∧
        seeds = terminalSettlementSeeds poolBytes p ∧
        execute p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
        nullifier.PlannedPairForestNullifierMarkerV1.impl.encoded_marker ready = .ok image ∧
        pair_forest.write_terminal_accounts_v1 accounts layout inputs.lane verified image created = .ok (.Ok ()) ∧
        Slice.index_usize accounts 2#usize = .ok la ∧
        (∃ pi pe, Slice.index_usize accounts pi = .ok pa ∧ (pi.val = 3 ∨ pi.val = 4) ∧
          pair_forest.terminal_page_write_v1 layout.page la.key inputs.lane.tree.root
            verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe)) ∧
        aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok le ∧
        account_write.write_account_data_v1 la 0#usize le (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
        pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()) ∧
        account_write.write_account_data_v1 markerAccount 0#usize
          aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
          (Array.to_slice image) = .ok (.Ok ()) ∧
        Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
        let preCpi := verifierPost {program_id := selected, accounts := vm, data := sent} vi afterMarker
        let afterSettlement := settlementPost p.instruction (Array.to_slice infos) seeds preCpi
        let final := terminalWritePost writePost la pa markerAccount le verified image pw afterSettlement
        preCpi p.vault = before p.vault ∧ preCpi p.destination = before p.destination ∧
        (∀ n, created = some n → n.val = (afterSettlement markerAccount.key).copied_data.deref.val.length) ∧
        (∀ key, key ≠ la.key → key ≠ pa.key → key ≠ markerAccount.key → final key = afterSettlement key) ∧
        AspisPayout.step (fixedPoolIds program sharedIdentity sharedHints)
          (terminalWithdrawalRequest master.key pub) (payoutPlan p).keys (physicalWorld before)
          (fun _ => physicalWorld final) id = some (physicalWorld final)
```

## prepare_layout_call — AspisPoolHandlerSourceChecks.lean:8

```lean
theorem prepare_layout_call {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    pair_forest.plan_pair_forest_spend_layout_v1 program accounts inputs.lane
      inputs.withdrawal inputs.hints = .ok (.Ok layout)
```

## terminal_write_locations — AspisPoolHandlerSourceChecks.lean:50

```lean
theorem terminal_write_locations
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize)
    (h : pair_forest.write_terminal_accounts_v1 accounts layout lane verified image created = .ok (.Ok ())) :
    ∃ laneAccount pageAccount markerAccount pageIndex pageWrite pageError laneEnd laneLen pageLen markerLen,
      Slice.index_usize accounts 2#usize = .ok laneAccount ∧
      Slice.index_usize accounts pageIndex = .ok pageAccount ∧
      Slice.index_usize accounts layout.marker_index = .ok markerAccount ∧
      pair_forest.terminal_page_write_v1 layout.page laneAccount.key lane.tree.root
        verified.authenticated.value.verified_afterstate = .ok (pageIndex,pageWrite,pageError) ∧
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok laneEnd ∧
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

## small_layout_add — AspisPoolLayoutChecks.lean:24

```lean
private theorem small_layout_add (x y : Usize) (h : x.val + y.val ≤ 32) :
    (Usize.wrapping_add x y).val = x.val + y.val
```

## spend_layout_checks — AspisPoolLayoutChecks.lean:32

```lean
theorem spend_layout_checks
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (withdrawal : Bool) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (h : pair_forest.plan_pair_forest_spend_layout_v1 program accounts lane withdrawal hints =
      .ok (.Ok layout)) :
    processor.require_unique_accounts accounts = .ok (.Ok ()) ∧
    (layout.marker_index.val = 4 ∨ layout.marker_index.val = 5) ∧
    layout.payer_index.val = layout.marker_index.val + 1 ∧
    layout.token_start.val = layout.marker_index.val + 7 ∧
    (match layout.page with
      | .Rollover n _ => n = 4#usize ∧ layout.marker_index.val = 5
      | _ => layout.marker_index.val = 4)
```

## repeat_true — AspisPoolUniqueKeys.lean:7

```lean
private theorem repeat_true (keys : Array solana_pubkey.Pubkey 18#usize)
    (count left right : Usize) :
    processor.keys_repeat_loop keys count true left right = .ok true
```

## scan_finish — AspisPoolUniqueKeys.lean:22

```lean
private theorem scan_finish
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 18#usize) (count left right : Usize)
    (hc : count.val ≤ 18) (hl : left.val ≤ count.val)
    (hr : right.val ≤ count.val + 1)
    (scanned : KeysScanned keys count left right)
    (h : processor.keys_repeat_loop keys count false left right = .ok false) :
    ∀ i j : Usize, i.val < j.val → j.val < count.val →
      ∀ a b, Array.index_usize keys i = .ok a →
        Array.index_usize keys j = .ok b → a ≠ b
```

## keys_repeat_false — AspisPoolUniqueKeys.lean:111

```lean
theorem keys_repeat_false
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (keys : Array solana_pubkey.Pubkey 18#usize) (count : Usize)
    (hc : count.val ≤ 18)
    (h : processor.keys_repeat keys count = .ok false) :
    ∀ i j : Usize, i.val < j.val → j.val < count.val →
      ∀ a b, Array.index_usize keys i = .ok a →
        Array.index_usize keys j = .ok b → a ≠ b
```

## copied_delta_physical — AspisPoolCopiedDeltaPhysical.lean:9

```lean
theorem copied_delta_physical
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (tokens : Slice solana_account_info.AccountInfo)
    (infos : Array solana_account_info.AccountInfo 5#usize) (back)
    (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (hi : vault.exact_withdrawal_transfer_account_infos_v1 tokens = .ok (.Ok infos,back))
    (hcall : executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)))
    (hdelta : vault.validate_exact_withdrawal_delta_v1 tokens p v.copied_data.deref d.copied_data.deref = .ok (.Ok ())) :
    AspisPayout.DeltaOk (payoutPlan p) (worldOfData (postData p.instruction (Array.to_slice infos) seeds))
```
