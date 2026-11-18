# STATE branch extension of the borrow audit

Snapshot: `aspis/state-20261117` at `78c12e43a64e408c7cac20cff299858bb5a1b944`. This is a source audit, not a replay. The original audit did not scan this branch. Its inherited shared modules are still governed by the original appendix; this extension scans all `AspisState*.lean` on this snapshot and traces imports as controls.

Eleven STATE files directly mention B/C1/CO/C2, containing fifteen affected theorem statements. Ten more are in the import closure. Importing an affected module does not by itself make a theorem affected. No consumer is re-established here.

| File:line | Theorem | Classification / migration |
|---|---|---|
| `AspisStateEntryOwner11.lean:22` | `initialize_root_vault_exclusion11` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateFreshExclusion6.lean:13` | `fresh_plan_excludes_occupied` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateInitializeExclusion11.lean:36` | `vault_plan_excludes_marker11` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateInitializeLog11.lean:36` | `initialize_computed_marker_exclusion11` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateMarkerAdmission.lean:21` | `classifier_excludes_occupied` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateMarkerAdmission.lean:103` | `terminal_admission` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateOwnerEndpoint7.lean:41` | `previous_endpoint_owner_not_identified7` | S-D: diagnostic, data-identical owner transport; preserve negative result, not sequence credit |
| `AspisStatePayerBoundary8.lean:29` | `fresh_target_excludes_marker8` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStatePayerBoundary8.lean:69` | `borrowed_token_excludes_marker8` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateTerminalBounds9.lean:102` | `terminal_computed_write_bounds9` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance; V-C1 conditional all-before full-copy restriction: replace with reached C1 and predecessor threading |
| `AspisStateTokenExtraction9.lean:36` | `read_token_not_marker9` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateTokenExtraction9.lean:138` | `deposit_plan_marker_frame9` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateTokenStage9.lean:77` | `deposit_root_writable_exclusion9` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateTokenStage9.lean:94` | `withdrawal_root_writable_exclusion9` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |
| `AspisStateWriteExclusion8.lean:13` | `checked_write_marker_frame8` | S-B: single-entry physical read; replace B with carried + EntryData + membership/provenance |

Exact affected theorem count: 15. S-B means safe singly from temporal B freezing, not that its other premises hold or that it is ready for a changing sequence. V-C1 is conditional on differing required post copies for the same successful call. No two-state B premise appears in these STATE-specific statements.

## Import controls

The remaining declarations in the eleven direct files are row-free source/provenance or owner-only controls. In particular `entry_owner_compat11`, `initialized_empty_reads_token11`, `initialize_computed_token11`, `plan_has_classifier`, `prepare_has_classifier`, `payer_marker_owner8`, the token selection lemmas, checked-write composition and length-only lemmas do not acquire B just by importing these files.

Ten transitive files (no direct B/C1/CO/C2 statement):

- `AspisStateInitializePlan11.lean`: `initialize_plan_vault11:24`.
- `AspisStateInitializeToken11.lean`: `initialize_token_call11:24`.
- `AspisStateMarkerPost.lean`: `planner_encodes_payload:12`, `preparation_encodes_nullifier:39`, `terminal_marker_image:87`, `marker_last_write:120`, `terminal_marker_last_write:144`.
- `AspisStateRealisationSizeFinding.lean`: `successful_source_arbitrary_endpoints:14`, `terminal_source_size_countermodel:54`.
- `AspisStateSeededMarker9.lean`: `seeded_call_success9:11`, `marker_address_is_seeded9:37`.
- `AspisStateSystemFunding11.lean`: `payer_exclusion11:17`, `seeded_marker_payer_exclusion11:32`, `marker_alias_forces_system11:47`, `system_marker_fields11:63`, `system_funding_marker_unchanged11:89`.
- `AspisStateSystemSigner9.lean`: `unit_success_branch9:12`, `payer_requires_signer9:22`, `refreshed_payer_requires_signer9:30`, `nonsigner_cannot_pay9:40`, `terminal_computed_payer_signer9:49`.
- `AspisStateTokenLogs9.lean`: `deposit_infos_order9:12`, `deposit_calls_exact9:55`, `deposit_computed_token_indices9:91`, `withdrawal_computed_token_indices9:121`.
- `AspisStateWriteBounds9.lean`: `checked_singleton9:25`, `checked_writes_fields9:36`, `checked_write_predecessor9:59`, `rootWrites_checked9:79`.
- `AspisStateWriteModel.lean`: `byte_write_row_satisfiable:33`, `write_row_and_size_satisfiable:48`, `lost_write_violates_row:60`, `oversized_marker_retains_suffix:75`.

These ten contain source/log/provenance extraction, System-owner reasoning, endpoint diagnostics and write models. Inspection of their complete signatures finds no hidden repeated-borrow package. They are not automatically suspended solely because of an import edge. Source re-key or caller integration may still require focused validation.

## Exact direct-file statements

The following snapshots retain complete statement binders and relevant local definitions for reproducibility; proofs are omitted.

### AspisStateEntryOwner11.lean

```lean
theorem entry_owner_compat11 (accounts : Slice solana_account_info.AccountInfo)
    (root : Execution21) (entryOwner : AspisContracts.EntryOwner accounts root) :
    Fold8.EntryOwner8 accounts root.pre

theorem initialize_root_vault_exclusion11
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (programDistinct : program ≠ system)
    (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : AspisContracts.EntryOwner accounts root)
    (plan : pair_forest.InitializePlanV1)
    (planned : pair_forest.plan_initialize_accounts_v1 program accounts = .ok (.Ok plan)) :
    ∃ mint account,
      Slice.index_usize accounts 9#usize = .ok mint ∧
      Slice.index_usize accounts 10#usize = .ok account ∧
      ¬ Fold8.ExistingMarker8 program root.pre account.key
```

### AspisStateFreshExclusion6.lean

```lean
theorem fresh_plan_excludes_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (state account.key).copied_owner)
    (expected : solana_pubkey.Pubkey) (bytes : Usize)
    (preparation : processor.FreshPdaPreparationV1)
    (accepted : processor.plan_fresh_program_pda account program expected bytes =
      .ok (.Ok preparation)) :
    ¬ Occupied program state account.key
```

### AspisStateInitializeExclusion11.lean

```lean
theorem initialized_empty_reads_token11
    (program pool mint : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (accepted : processor.require_initialized_empty_vault program pool mint account = .ok (.Ok ())) :
    Fold9.ReadToken9 account

theorem vault_plan_excludes_marker11
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program pool mint system : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (programDistinct : program ≠ system)
    (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (before account.key).copied_owner)
    (preparation : processor.VaultPreparationV1)
    (accepted : processor.plan_vault_initialization program pool mint account = .ok (.Ok preparation)) :
    ¬ Fold8.ExistingMarker8 program before account.key
```

### AspisStateInitializeLog11.lean

```lean
theorem initialize_computed_token11 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (r out : R) (log : List (CallRecord R)) (program pool : solana_pubkey.Pubkey)
    (mint account token payer system : solana_account_info.AccountInfo)
    (payerOwner : solana_pubkey.Pubkey)
    (h : processor.initialize_vault_account (logged inst) (r,[]) program pool mint account token
      payer payerOwner system .CreateAndInitialize = .ok (.Ok (),(out,log))) :
    ∃ prior pre ix copy,
      inst.invoke_copy_v1 prior ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize = .ok (.Ok copy,out) ∧
      log = pre ++ [.invoke_copy_v1 prior out ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize (.Ok copy)] ∧
      (∀ key, instructionWritable ix key ↔ key = account.key)

theorem initialize_computed_marker_exclusion11 {R : Type} (inst : processor.PoolCpiRuntimeV1 R)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program pool systemIdKey : solana_pubkey.Pubkey)
    (systemId : solana_sdk_ids.system_program.id = .ok systemIdKey)
    (programDistinct : program ≠ systemIdKey)
    (r out : R) (log : List (CallRecord R))
    (mint account token payer system : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (before account.key).copied_owner)
    (planned : processor.plan_vault_initialization program pool mint.key account =
      .ok (.Ok .CreateAndInitialize))
    (payerOwner : solana_pubkey.Pubkey)
    (h : processor.initialize_vault_account (logged inst) (r,[]) program pool mint account token
      payer payerOwner system .CreateAndInitialize = .ok (.Ok (),(out,log))) :
    ∃ prior pre ix copy,
      inst.invoke_copy_v1 prior ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize = .ok (.Ok copy,out) ∧
      log = pre ++ [.invoke_copy_v1 prior out ix
        (Array.to_slice (Array.make 3#usize [account,mint,token])) 0#usize (.Ok copy)] ∧
      ∀ key, Fold8.ExistingMarker8 program before key → ¬ instructionWritable ix key
```

### AspisStateMarkerAdmission.lean

```lean
def Occupied (program : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) : Prop

theorem classifier_excludes_occupied
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (ownerRead : account.owner = (state account.key).copied_owner)
    (preparation : nullifier.NullifierMarkerPreparationV1)
    (accepted : nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok preparation)) :
    ¬ Occupied program state account.key

theorem plan_has_classifier
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (payload : aspis_statement.pool_v1.nullifier_marker.PoolV1NullifierMarkerV1)
    (planned : nullifier.PlannedPairForestNullifierMarkerV1)
    (h : nullifier.plan_pair_forest_nullifier_marker_consumption_v1 program account payload =
      .ok (.Ok planned)) :
    ∃ preparation, nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok preparation)

theorem prepare_has_classifier {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo) (inputs : pair_forest.TerminalInputsV1)
    (rent : solana_rent.Rent) (runtime runtimeOut : R)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (marker : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan : Option vault.LegacyWithdrawalTransferPlanV1) (created : Option Usize)
    (h : pair_forest.prepare_terminal_marker_v1 inst program accounts inputs rent runtime =
      .ok (.Ok (layout,marker,plan,created),runtimeOut)) :
    ∃ account preparation,
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      nullifier.classify_nullifier_marker_account_v1 program account = .ok (.Ok preparation)

theorem terminal_admission
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrowRow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (ownerRead : ∀ i account, Slice.index_usize accounts i = .ok account →
      account.owner = (state account.key).copied_owner)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime runtimeOut : processor.SolanaPoolCpiRuntimeV1)
    (h : pair_forest.process_pair_forest_terminal_v1
      processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
      program accounts data slot rent runtime = .ok (.Ok (),runtimeOut)) :
    ∃ inputs layout marker plan created rt1 account,
      pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) ∧
      pair_forest.prepare_terminal_marker_v1
        processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1
        program accounts inputs rent runtime = .ok (.Ok (layout,marker,plan,created),rt1) ∧
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      ¬ Occupied program state account.key
```

### AspisStateOwnerEndpoint7.lean

```lean
theorem previous_endpoint_owner_iff7
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (previous current : Execution21)
    (row : AspisContracts.RuntimeFaithfulPool6 program accounts data
      unsigned signed verifier writePost previous)
    (committed : previous.RootSuccess)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (computed : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    (thread : current.pre = previous.post)
    (account : solana_account_info.AccountInfo) :
    account.owner = (current.pre account.key).copied_owner ↔
      account.owner = (fold unsigned signed verifier writePost previous.pre log account.key).copied_owner

theorem previous_endpoint_owner_not_identified7
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (post : WriteDataPostState)
    (writeRow : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (invoke : InvocationSemantics)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (owner : solana_pubkey.Pubkey)
    (nextAccounts : Slice solana_account_info.AccountInfo) (index : Usize)
    (account : solana_account_info.AccountInfo)
    (passed : Slice.index_usize nextAccounts index = .ok account)
    (different : owner ≠ account.owner)
    (log : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (shape : log.all noPool = true)
    (computed : Log5.processTrace5 program accounts data [] = .ok (.Ok (),log))
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey) :
    ∃ (writePost : WriteDataPostState) (previous current : Execution21),
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame invoke identityUnsigned ∧
      AspisContracts.RuntimeFaithfulPool6 program accounts data
        unsigned signed identityUnsigned writePost previous ∧
      previous.RootSuccess ∧ current.pre = previous.post ∧
      AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
        (fun key => (previous.pre key).copied_data.deref) ∧
      Slice.index_usize nextAccounts index = .ok account ∧
      (∀ key, (previous.pre key).copied_data = (entry key).copied_data) ∧
      ¬ account.owner = (current.pre account.key).copied_owner
```

### AspisStatePayerBoundary8.lean

```lean
def EntryOwner8 (accounts : Slice solana_account_info.AccountInfo)
    (state : PhysicalAccountState) : Prop

def ExistingMarker8 (program : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) : Prop

theorem fresh_target_excludes_marker8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts state)
    (index : Usize) (account : solana_account_info.AccountInfo)
    (passed : Slice.index_usize accounts index = .ok account)
    (expected : solana_pubkey.Pubkey) (bytes : Usize)
    (preparation : processor.FreshPdaPreparationV1)
    (accepted : processor.plan_fresh_program_pda account program expected bytes =
      .ok (.Ok preparation)) :
    ¬ ExistingMarker8 program state account.key

theorem payer_marker_owner8
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (state : PhysicalAccountState) (program : solana_pubkey.Pubkey)
    (accounts : Slice solana_account_info.AccountInfo)
    (entryOwner : EntryOwner8 accounts state)
    (index : Usize) (payer system : solana_account_info.AccountInfo)
    (passed : Slice.index_usize accounts index = .ok payer)
    (marker : ExistingMarker8 program state payer.key)
    (accepted : processor.require_payer_and_system_program payer system = .ok (.Ok ())) :
    solana_sdk_ids.system_program.id = .ok program

theorem borrowed_token_excludes_marker8
    (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (guard : core.cell.Ref (Slice U8))
    (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
    (bytes : Slice U8) (token : vault.LegacyTokenAccountV1)
    (read : solana_account_info.AccountInfo.try_borrow_data account = .ok (.Ok guard,release))
    (deref : core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes)
    (parsed : vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)) :
    ¬ ExistingMarker8 program state account.key
```

### AspisStateTerminalBounds9.lean

```lean
theorem checked_append9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState) (xs ys : List (Entry R))
    (first : CheckedWrites9 post before xs)
    (second : CheckedWrites9 post (fold u s v post before xs) ys) :
    CheckedWrites9 post before (xs ++ ys)

theorem emitted_write_log9 {R : Type}
    (a : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (initial out : List (Entry R))
    (computed : emit (account_write.write_account_data_v1 a start stop bytes)
      (Entry.WRITE a start stop bytes) initial = .ok (.Ok (),out)) :
    out = initial ++ [.WRITE a start stop bytes (.Ok ())]

def AllWriteBounds9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState) (log : List (Entry R)) : Prop

theorem checked_suffix_bounds9 {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (post : WriteDataPostState) (before : PhysicalAccountState)
    (initial suffix : List (Entry R))
    (noWrite : initial.all (fun e => !e.isWrite) = true)
    (checked : CheckedWrites9 post (fold u s v post before initial) suffix) :
    AllWriteBounds9 u s v post before (initial ++ suffix)

theorem terminal_computed_write_bounds9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsigned)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame signed)
    (createFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame createExecute signed)
    (invoke : InvocationSemantics) (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out)) :
    ∃ (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
      (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
      (created : Option Usize) (prior suffix : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      terminalWrites accounts layout inputs.lane verified image created prior = .ok (.Ok (),out) ∧
      out = prior ++ suffix ∧ prior.all (fun e => !e.isWrite) = true ∧
      CheckedWrites9 writePost (fold unsigned signed verifier writePost before prior) suffix ∧
      AllWriteBounds9 unsigned signed verifier writePost before out
```

### AspisStateTokenExtraction9.lean

```lean
def ReadToken9 (account : solana_account_info.AccountInfo) : Prop

theorem parsed_token_branch9 (bytes : Slice U8)
    (result : core.result.Result vault.LegacyTokenAccountV1 solana_program_error.ProgramError)
    (token : vault.LegacyTokenAccountV1)
    (parsed : vault.parse_legacy_token_account_v1 bytes = .ok result)
    (branch : core.result.Result.Insts.CoreOpsTry.branch result =
      .ok (core.ops.control_flow.ControlFlow.Continue token)) :
    vault.parse_legacy_token_account_v1 bytes = .ok (.Ok token)

theorem read_token_not_marker9 (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (read : ReadToken9 account) : ¬ Fold8.ExistingMarker8 program state account.key

theorem deposit_five_values9 (accounts : Slice solana_account_info.AccountInfo)
    (five : Array solana_account_info.AccountInfo 5#usize) (back)
    (h : vault.exact_five_accounts accounts = .ok (.Ok five,back)) :
    ∃ m s a v t,
      Slice.index_usize accounts 0#usize = .ok m ∧
      Slice.index_usize accounts 1#usize = .ok s ∧
      Slice.index_usize accounts 2#usize = .ok a ∧
      Slice.index_usize accounts 3#usize = .ok v ∧
      Slice.index_usize accounts 4#usize = .ok t ∧
      five = Array.make 5#usize [m,s,a,v,t]

theorem deposit_plan_tokens9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount = .ok (.Ok p)) :
    ∃ source vaultAccount,
      Slice.index_usize accounts 1#usize = .ok source ∧
      Slice.index_usize accounts 3#usize = .ok vaultAccount ∧
      ReadToken9 source ∧ ReadToken9 vaultAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = vaultAccount.key)

theorem withdrawal_plan_tokens9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program pool destination : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (hints : Option vault.VaultBumpHintsV1) (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : vault.plan_legacy_withdrawal_transfer_from_identity_v1 program pool identity accounts destination amount hints = .ok (.Ok p)) :
    ∃ vaultAccount destAccount,
      Slice.index_usize accounts 1#usize = .ok vaultAccount ∧
      Slice.index_usize accounts 2#usize = .ok destAccount ∧
      ReadToken9 vaultAccount ∧ ReadToken9 destAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = vaultAccount.key ∨ key = destAccount.key)

theorem deposit_plan_marker_frame9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (state : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref))
    (program pool : solana_pubkey.Pubkey)
    (identity : aspis_statement.pool_v1.format.PoolIdentityV1)
    (accounts : Slice solana_account_info.AccountInfo) (amount : U32)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : vault.plan_legacy_deposit_transfer_from_identity_v1 program pool identity accounts amount = .ok (.Ok p)) :
    ∀ key, Fold8.ExistingMarker8 program state key → ¬ instructionWritable p.instruction key
```

### AspisStateTokenStage9.lean

```lean
theorem deposit_root_tokens9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count = .ok (.Ok p)) :
    ∃ source vaultAccount,
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok source ∧
      Slice.index_usize accounts (Usize.wrapping_add start 3#usize) = .ok vaultAccount ∧
      ReadToken9 source ∧ ReadToken9 vaultAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = source.key ∨ key = vaultAccount.key)

theorem withdrawal_root_tokens9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints = .ok (.Ok (some p))) :
    ∃ vaultAccount destAccount,
      Slice.index_usize accounts (Usize.wrapping_add start 1#usize) = .ok vaultAccount ∧
      Slice.index_usize accounts (Usize.wrapping_add start 2#usize) = .ok destAccount ∧
      ReadToken9 vaultAccount ∧ ReadToken9 destAccount ∧
      (∀ key, instructionWritable p.instruction key ↔ key = vaultAccount.key ∨ key = destAccount.key)

theorem deposit_root_writable_exclusion9
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.DepositInputsV1) (start count : Usize)
    (p : vault.LegacyDepositTransferPlanV1)
    (h : pair_forest.plan_deposit_transfer_v1 program accounts inputs start count = .ok (.Ok p)) :
    ∀ key, Fold8.ExistingMarker8 program entry key → ¬ instructionWritable p.instruction key

theorem withdrawal_root_writable_exclusion9
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (entry : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (entry key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (masterAccount : solana_account_info.AccountInfo)
    (master : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestMasterV1)
    (request : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
    (start : Usize) (hints : pair_forest.PoolV1PairForestTerminalBumpHintsV1)
    (p : vault.LegacyWithdrawalTransferPlanV1)
    (h : pair_forest.plan_terminal_withdrawal_v1 program accounts masterAccount master request start hints = .ok (.Ok (some p))) :
    ∀ key, Fold8.ExistingMarker8 program entry key → ¬ instructionWritable p.instruction key
```

### AspisStateWriteExclusion8.lean

```lean
theorem checked_write_marker_frame8
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (start stop : Usize) (bytes : Slice U8) (len : Usize)
    (lengthRead : pair_forest.account_data_len_v1 account = .ok (.Ok len))
    (nonMarkerSize : len.val ≠ 208)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (success : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, ExistingMarker8 program before key →
      post account start stop bytes before key = before key

theorem forest_image_sizes_exclude_marker8 (len : Usize)
    (forestSize : len = 384#usize ∨ len = 768#usize) : len.val ≠ 208
```
