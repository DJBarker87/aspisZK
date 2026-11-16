# Round 8 full theorem statements

All statements below are in namespace AspisRefine.Pool except the Adapter corollary.

## stage2_e1d_s2entry

`AspisAdapterRuntimeE1dS2Entry.lean:12`

```lean
theorem stage2_e1d_s2entry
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

## worldOfData_parsed

`AspisPoolRuntimeWorld.lean:17`

```lean
theorem worldOfData_parsed (data : solana_pubkey.Pubkey → Slice U8)
    (key : solana_pubkey.Pubkey) (token : vault.LegacyTokenAccountV1)
    (h : vault.parse_legacy_token_account_v1 (data key) = .ok (.Ok token)) :
    worldOfData data key = some (tokenView token)
```

## delta_account_keys

`AspisPoolRuntimeWorld.lean:29`

```lean
theorem delta_account_keys
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (accounts : Slice solana_account_info.AccountInfo)
    (p : vault.LegacyWithdrawalTransferPlanV1) (v d : Slice U8)
    (h : vault.validate_exact_withdrawal_delta_v1 accounts p v d = .ok (.Ok ())) :
    ∃ va da,
      Slice.index_usize accounts 1#usize = .ok va ∧
      Slice.index_usize accounts 2#usize = .ok da ∧
      va.key = p.vault ∧ da.key = p.destination
```

## settle_delta_runtime_world

`AspisPoolRuntimeWorld.lean:57`

```lean
theorem settle_delta_runtime_world
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo)
    (master : solana_account_info.AccountInfo) (start : Usize)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.settle_terminal_withdrawal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      runtime accounts master start (some p) = .ok (.Ok (),runtimeOut)) :
    ∃ (infos : Array solana_account_info.AccountInfo 5#usize)
      (seeds : Slice (Slice (Slice U8))) (v d : account_write.AccountCopyV1),
      executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      AspisPayout.DeltaOk (payoutPlan p)
        (worldOfData (postData p.instruction (Array.to_slice infos) seeds))
```

## resultKey_ok

`AspisPoolFixedIds.lean:25`

```lean
theorem resultKey_ok (fallback key : solana_pubkey.Pubkey) :
    resultKey fallback (.ok key) = key
```

## stored_match_address

`AspisPoolFixedIds.lean:57`

```lean
theorem stored_match_address
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (seeds : Slice (Slice U8)) (program key : solana_pubkey.Pubkey)
    (h : registry.stored_bump_address_matches seeds program key = .ok true) :
    solana_pubkey.Pubkey.create_program_address seeds program = .ok (.Ok key)
```

## vault_check_stored_address

`AspisPoolFixedIds.lean:76`

```lean
theorem vault_check_stored_address
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (program pool key : solana_pubkey.Pubkey) (hints : vault.VaultBumpHintsV1)
    (h : vault.withdrawal_vault_address_ok_v1 program pool key (some hints) = .ok true) :
    storedAddress program pool vault.POOL_V1_VAULT_TOKEN_ACCOUNT_SEED hints.vault_token_account =
      .ok (.Ok key)
```

## authority_check_stored_address

`AspisPoolFixedIds.lean:92`

```lean
theorem authority_check_stored_address
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (program pool key owner authority : solana_pubkey.Pubkey)
    (executable signer writable empty : Bool) (hints : vault.VaultBumpHintsV1) (bump : U8)
    (h : vault.withdrawal_vault_authority_v1 program pool key owner executable signer writable empty
      (some hints) = .ok (.Ok (authority,bump))) :
    storedAddress program pool vault.POOL_V1_VAULT_AUTHORITY_SEED hints.vault_authority =
      .ok (.Ok key)
```

## identity_plan_fixed_keys

`AspisPoolFixedIds.lean:112`

```lean
theorem identity_plan_fixed_keys
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (identity pool)
      accounts destination amount (some (hints pool)) = .ok (.Ok p)) :
    p.vault = (fixedPoolIds program identity hints).vaultOf pool ∧
    p.authority = (fixedPoolIds program identity hints).authorityOf pool ∧
    p.mint = (fixedPoolIds program identity hints).mintOf pool
```

## identity_plan_prestate

`AspisPoolPlanWorld.lean:10`

```lean
theorem identity_plan_prestate
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrowBytes : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity
      accounts destination amount hints = .ok (.Ok p)) :
    p.destination = destination ∧ p.amount.val = amount.val ∧ 0 < p.amount.val ∧
    ∃ v d,
      worldOfData preData p.vault = some (tokenView v) ∧
      worldOfData preData p.destination = some (tokenView d) ∧
      v.mint = p.mint ∧ d.mint = p.mint ∧ v.authority = p.authority ∧
      p.amount.val ≤ v.amount.val ∧
      p.vault_after.val = v.amount.val - p.amount.val ∧
      p.destination_after.val = d.amount.val + p.amount.val
```

## identity_plan_model

`AspisPoolPlanWorld.lean:91`

```lean
theorem identity_plan_model
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrowBytes : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : solana_pubkey.Pubkey → aspis_statement.pool_v1.format.PoolIdentityV1)
    (hints : solana_pubkey.Pubkey → vault.VaultBumpHintsV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool (identity pool)
      accounts destination amount (some (hints pool)) = .ok (.Ok p)) :
    AspisPayout.plan (fixedPoolIds program identity hints)
      (identityWithdrawalRequest program pool destination identity hints amount)
      (payoutPlan p).keys (worldOfData preData) = some (payoutPlan p)
```

## identity_settlement_step

`AspisPoolStepWorld.lean:16`

```lean
theorem identity_settlement_step
    (eqContract : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (okAnd : AspisContracts.CoreOptionResultCombinators.poolIsOkAnd)
    (preData : solana_pubkey.Pubkey → Slice U8)
    (borrowBytes : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes preData)
    (executeAndCopy : SignedCopyTwoSemantics) (postData : InvocationPostData)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo executeAndCopy)
    (visibility : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyTwoData executeAndCopy postData)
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
      executeAndCopy p.instruction (Array.to_slice infos) seeds 0#usize 2#usize = .ok (.Ok (v,d)) ∧
      AspisPayout.step (fixedPoolIds program identity hints)
        (identityWithdrawalRequest program master.key destination identity hints amount)
        (payoutPlan p).keys (worldOfData preData)
        (fun _ => worldOfData (postData p.instruction (Array.to_slice infos) seeds)) id =
        some (worldOfData (postData p.instruction (Array.to_slice infos) seeds))
```
