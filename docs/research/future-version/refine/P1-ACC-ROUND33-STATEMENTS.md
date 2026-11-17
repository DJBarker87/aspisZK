# P1-ACC round 33 — full-log marker lengths; ownership closure incomplete

**The ONE requested MARKER-SIZE deliverable is not fully established.** The complete actual terminal combined log now has a proved 208-byte marker at the final-WRITE predecessor and root exit; the 209-byte endpoint is excluded. Pool ownership in the no-creation branch still requires the entry metadata equation. It is retained as an implication in the conclusion, not assumed or hidden in a new contract. Status: target not yet established.

Read /Users/dominic/ZK/AGENTS.md completely and the round-32 lead review. Merged origin/future-version first at b539c78aba0. RuntimeFaithful31 is **ADOPTED**, per OWNER-DECISIONS-20261117 item 7 and the round-32 lead review. Its historical source comment remains unchanged; it does not override the adoption record. No row is adopted by this lane.

## Exact result and remaining owner observation

`AspisMarkerFullFold33.root_marker_size` proves, for a successful actual `Combined30.run solana ... []` and a RootSuccess root satisfying adopted RuntimeFaithful31, that there are the actual source layout, marker account, image and `priorLog` with:

```lean
Slice.index_usize accounts layout.marker_index = .ok account
out = priorLog ++ [.WRITE account 0#usize
  aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
  (Array.to_slice markerImage) (.Ok ())]
(fold unsigned signed verifier writePost root.pre priorLog account.key).copied_data.deref.val.length = 208
(root.post account.key).copied_data.deref.val.length = 208
(root.post account.key).copied_data.deref.val.length ≠ 209
```

The remaining conclusion is explicitly:

```lean
(root.pre account.key).copied_owner = account.owner →
  (root.post account.key).copied_owner = program ∧
  (root.post account.key).copied_data.deref.val.length = 208
```

Thus the exact STATE owner/length conjunction is available **after** the entry metadata equation is justified; it has not been established from the supplied adopted contracts alone. A clarification requesting the existing STATE entry observation was sent, with no answer incorporated. No permission or row adoption is inferred from silence.

The no-creation source recheck proves `account.owner = program` and reads 208 bytes; its log is empty, so the physical owner remains `(root.pre account.key).copied_owner`. The creation branch instead establishes the physical Pool owner and length through the returned copy, including funding/allocation predecessors. The verifier preserves all fields globally. Settlement preserves the marker, lane and page because the actual plan's only writable keys are its vault and destination, which source uniqueness separates from the prefix. Every checked WRITE preserves all owners and lengths on its actual predecessor, including both page append WRITEs. No account-disjointness or write-bound hypothesis is added to the full-fold/root theorems; these are derived from successful source checks.

`Execution21.pre` is an arbitrary PhysicalAccountState carried by the root. RootSuccess only checks the root success flag. SourceCall21 binds source accounts to the root account slice but does not equate AccountInfo.owner with pre.copied_owner. RuntimeFaithful31 equates post with the fold over pre; it has no entry observation. The adopted byte-read contract observes bytes only. These definitions do not supply the missing metadata equation. STATE's unchanged `AspisStateMarkerAdmission.terminal_admission` has its own explicit ownerRead observation. Round 32's `owner_change_preserves_borrow` and `entry_owner_not_identified` remain interface evidence for this gap; no actual validator violation, successful fixture existence, or joint actual-runtime counterexample is asserted.

This round therefore closes full-log **length** composition and endpoint-209 exclusion, while leaving the requested ownership closure explicit. It does not silently rename this partial result into the requested complete deliverable.

## Hypotheses and classification

All statements below are complete, including implicit generic type parameters and every assertion premise. The local notation `solana` means `processor.SolanaPoolCpiRuntimeV1.Insts.Aspis_poolProcessorPoolCpiRuntimeV1`.

- `fold_append` is fold algebra, not source refinement.
- Verifier log theorems are emitted-source-to-computed-log consequences. `verifier_fold` is their physical interpretation under the existing form-6 boundary/frame rows. Local invoke is generic; the root theorem instantiates it with `verifierInvocation VerifierAccepts response`, not a free final callback. No acceptance or payment property is inferred.
- `settlement_fold_frame` is a local present-plan invocation/frame consequence; its writable-set source precondition is discharged by `settlement_prefix_frame`, using actual identity planning, delta account keys, source range arithmetic and account uniqueness. The latter covers both plan branches.
- `seed_log_frame`, `marker_log_fields`, `marker_log_frame` are source-log/physical creation consequences, using round-32 creation receipts. `marker_log_fields` exposes the no-creation owner distinction.
- `rootWrites_source`, `rootWrites_fold`, `terminalWrites_fold` relate actual returned WRITE logs to the emitted source or their ordered physical interpretation. `terminalWrites_fold` retains all source reads, bounds, primitive successes and the actual pre-marker log. The witness-selection elaborator reads local source equations to select existential witnesses; its output is a kernel-checked constructor proof and introduces no assumption or axiom.
- `checked_write_fields`, `root_page_fields`, `terminal_post_fields` are local checked-write compositions. Their local source-length bindings, guards and primitive successes are caller obligations discharged in the full fold.
- `full_fold_marker` is conditional emitted-source-to-full-physical-fold refinement, not a validator theorem. `root_marker_size` transfers its lengths through adopted RuntimeFaithful31. Neither proves the missing entry metadata observation or a composed security theorem.

Contract premises are the unchanged Prop-valued contracts SdkTypeModels.poolPubkeyEq; S2TrustedSdkBorrow.poolAccountInfoClone and poolTryBorrowDataBytes; SdkInstructionBuilders.poolAccountMeta and create/allocate/assign/transfer writable sets; RuntimeCpi unsigned/signed/copy-one/form-6/copy-two boundary, copy visibility and frame clauses; AccountWriteBoundary.poolWriteData; and, only at root transfer, adopted RuntimeFaithful31. The byte-read contract is instantiated at root.pre, never globally over arbitrary intermediate snapshots. Copies and frames are applied at each predecessor. No new trust contract, PlatformWord64, whole-handler invariant, final-marker property, marker-size premise, or mutation-effect witness is assumed. Source-success equations and RootSuccess identify the named successful domain. Local helper observations and bounds are printed below; the whole-fold theorem derives them.

Wrapping arithmetic is reused from unchanged `write_range_checked`, spend_layout_checks, successful range-add and disjointness results, with receipts in REUSE. The range-subtraction no-wrap fact is proved from successful bounds; the layout and token-endpoint arithmetic use their source preconditions and remain width-generic. No large concrete reduction is introduced. No model, Rust, emitted Lean, Aeneas or library source was changed.

## Statements, file:line and scope

All names are in `AspisRefine.State.MarkerFold33`; open namespaces match the source. Full source statements follow.

### fold_append

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:13`. Classification and limits as above.

```lean
theorem fold_append {R : Type} (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) (before : PhysicalAccountState)
    (xs ys : List (Entry R)) :
    fold u s v w before (xs ++ ys) = fold u s v w (fold u s v w before xs) ys
```

### verifier_readonly_log

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:19`. Classification and limits as above.

```lean
theorem verifier_readonly_log {V : Type} (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (inst : pair_forest_dispatch.PairForestVerifierRuntimeV1 V)
    (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v after : V)
    (initial out : List (VerifierRecord V))
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1)
    (h : pair_forest_dispatch.invoke_pair_forest_terminal_with_runtime_v1 (loggedVerifier inst)
      plan proof master checkpoint lane registry program checkpoints (v,initial) = .ok (.Ok answer,(after,out))) :
    ∃ ix infos returnedProgram returnedBytes,
      inst.invoke_for_return_data_v1 v ix infos = .ok (.Ok (some (returnedProgram,returnedBytes)),after) ∧
      out = initial ++ [.invoke_for_return_data v after ix infos (.Ok (some (returnedProgram,returnedBytes)))] ∧
      (∀ key, ¬ instructionWritable ix key)
```

### verifierStage_readonly

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:99`. Classification and limits as above.

```lean
theorem verifierStage_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta) (plan : pair_forest_dispatch.PlannedPairForestDispatchV1)
    (proof master checkpoint lane : solana_account_info.AccountInfo)
    (registry : Slice solana_account_info.AccountInfo) (program : solana_account_info.AccountInfo)
    (checkpoints : Slice solana_account_info.AccountInfo) (v v' : Unit)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : verifierStage plan proof master checkpoint lane registry program checkpoints v initial =
      .ok ((.Ok answer,v'),out)) : ReadonlySuffix initial out
```

### dispatchTrace_readonly

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:120`. Classification and limits as above.

```lean
theorem dispatchTrace_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (pool_program : solana_pubkey.Pubkey)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (proof : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo)
  (request :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (initial out : List (Entry R))
    (h : dispatchTrace pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok (.Ok answer,out)) : ReadonlySuffix initial out
```

### hostVerify_readonly

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:144`. Classification and limits as above.

```lean
theorem hostVerify_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (self : pair_forest.SolanaPairForestTerminalHostV1)
  (pool_program : solana_pubkey.Pubkey)
  (master : solana_account_info.AccountInfo)
  (checkpoint : solana_account_info.AccountInfo)
  (lane : solana_account_info.AccountInfo)
  (policy : aspis_statement.pool_v1.format.VerifierPolicyV1)
  (registry_accounts : Slice solana_account_info.AccountInfo)
  (verifier_program : solana_account_info.AccountInfo)
  (proof : solana_account_info.AccountInfo)
  (verifier_checkpoint : Slice solana_account_info.AccountInfo)
  (request :
  aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1)
  (current_slot : Std.U64)
    (answer : pair_forest_dispatch.AuthenticatedPairForestResultV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : hostVerify self pool_program master checkpoint lane policy registry_accounts verifier_program proof verifier_checkpoint request current_slot initial = .ok ((.Ok answer,hostOut),out)) : ReadonlySuffix initial out
```

### verifyTrace_readonly

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:169`. Classification and limits as above.

```lean
theorem verifyTrace_readonly {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
  (program_id : solana_pubkey.Pubkey)
  (accounts : Slice solana_account_info.AccountInfo)
  (inputs : pair_forest.TerminalInputsV1)
  (layout : pair_forest.PairForestSpendLayoutV1) (current_slot : Std.U64)
  (host : Unit)
    (answer : pair_forest.TerminalVerifiedV1) (hostOut : Unit) (initial out : List (Entry R))
    (h : verifyTrace program_id accounts inputs layout current_slot host initial = .ok ((.Ok answer,hostOut),out)) : ReadonlySuffix initial out
```

### verifier_fold

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:191`. Classification and limits as above.

```lean
theorem verifier_fold {R : Type}
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (boundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1) (layout : pair_forest.PairForestSpendLayoutV1)
    (slot : U64) (host after : Unit) (verified : pair_forest.TerminalVerifiedV1)
    (initial out : List (Entry R))
    (h : verifyTrace program accounts inputs layout slot host initial = .ok ((.Ok verified,after),out)) :
    fold u s v w before out = fold u s v w before initial
```

### settlement_fold_frame

`docs/research/future-version/lean/refine/AspisMarkerCpiFold33.lean:213`. Classification and limits as above.

```lean
theorem settlement_fold_frame
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (before : PhysicalAccountState)
    (r after : processor.SolanaPoolCpiRuntimeV1)
    (accounts : Slice solana_account_info.AccountInfo) (master : solana_account_info.AccountInfo)
    (start : Usize) (p : vault.LegacyWithdrawalTransferPlanV1)
    (writable : ∀ key, instructionWritable p.instruction key ↔ key = p.vault ∨ key = p.destination)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged solana) (r,[]) accounts master start (some p) =
      .ok (.Ok (),(after,calls))) :
    ∀ key, key ≠ p.vault → key ≠ p.destination →
      fold u s v w before (calls.map Entry.pool) key = before key
```

### seed_log_frame

`docs/research/future-version/lean/refine/AspisMarkerPrepareFold33.lean:15`. Classification and limits as above.

```lean
theorem seed_log_frame
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState) (unsignedPost : InvocationPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (runtime after : processor.SolanaPoolCpiRuntimeV1) (copy : account_write.AccountCopyV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (trace : LoggedSeedCalls solana payer account base system seed size owner seeds runtime copy after calls) :
    ∀ key, key ≠ payer.key → key ≠ account.key →
      fold unsignedPost post verifier writePost before (calls.map Entry.pool) key = before key
```

### marker_log_fields

`docs/research/future-version/lean/refine/AspisMarkerPrepareFold33.lean:92`. Classification and limits as above.

```lean
theorem marker_log_fields
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime,[]) program master seeds account payer system planned rent =
      .ok (.Ok (ready,created),(after,calls))) :
    let state
```

### marker_log_frame

`docs/research/future-version/lean/refine/AspisMarkerPrepareFold33.lean:140`. Classification and limits as above.

```lean
theorem marker_log_frame
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (createMeta : AspisContracts.SdkInstructionBuilders.createWithSeedWritable)
    (allocateMeta : AspisContracts.SdkInstructionBuilders.allocateWithSeedWritable)
    (assignMeta : AspisContracts.SdkInstructionBuilders.assignWithSeedWritable)
    (transferMeta : AspisContracts.SdkInstructionBuilders.transferWritable)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (post : SignedInvocationPostState) (unsignedPost : InvocationPostState)
    (unsignedFrame : AspisContracts.RuntimeCpi.poolInvokeUnsignedFrame unsignedPost)
    (signedFrame : AspisContracts.RuntimeCpi.poolInvokeSignedFrame post)
    (copyFrame : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneFrame execute post)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (created : Option Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime,[]) program master seeds account payer system planned rent =
      .ok (.Ok (ready,created),(after,calls))) :
    ∀ key, key ≠ payer.key → key ≠ account.key →
      fold unsignedPost post verifier writePost before (calls.map Entry.pool) key = before key
```

### settlement_prefix_frame

`docs/research/future-version/lean/refine/AspisMarkerPrepareFold33.lean:184`. Classification and limits as above.

```lean
theorem settlement_prefix_frame
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (frame : AspisContracts.RuntimeCpi.poolFrame execute s)
    (before : PhysicalAccountState)
    (r after : processor.SolanaPoolCpiRuntimeV1)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (inputs : pair_forest.TerminalInputsV1)
    (plannerMaster settlementMaster : solana_account_info.AccountInfo)
    (start : Usize) (plan : Option vault.LegacyWithdrawalTransferPlanV1)
    (unique : processor.require_unique_accounts accounts = .ok (.Ok ()))
    (planned : pair_forest.plan_terminal_withdrawal_v1 program accounts plannerMaster inputs.master
      inputs.request start inputs.hints = .ok (.Ok plan))
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (h : pair_forest.settle_terminal_withdrawal_v1 (logged solana) (r,[]) accounts settlementMaster start plan =
      .ok (.Ok (),(after,calls))) :
    ∀ i account, i.val < start.val → Slice.index_usize accounts i = .ok account →
      fold u s v w before (calls.map Entry.pool) account.key = before account.key
```

### rootWrites_fold

`docs/research/future-version/lean/refine/AspisMarkerWriteFold33.lean:12`. Classification and limits as above.

```lean
theorem rootWrites_fold {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (before : PhysicalAccountState)
    (page : solana_account_info.AccountInfo) (pw : pair_forest.RootPageWriteV1)
    (initial out : List (Entry R))
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    fold u s v w before out = rootPagePost w page pw (fold u s v w before initial)
```

### rootWrites_source

`docs/research/future-version/lean/refine/AspisMarkerWriteFold33.lean:29`. Classification and limits as above.

```lean
theorem rootWrites_source {R : Type} (page : solana_account_info.AccountInfo)
    (pw : pair_forest.RootPageWriteV1) (initial out : List (Entry R))
    (h : rootWrites page pw initial = .ok (.Ok (),out)) :
    pair_forest.write_root_page_v1 page pw = .ok (.Ok ())
```

### terminalWrites_fold

`docs/research/future-version/lean/refine/AspisMarkerWriteFold33.lean:101`. Classification and limits as above.

```lean
theorem terminalWrites_fold {R : Type}
    (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState)
    (w : WriteDataPostState) (before : PhysicalAccountState)
    (accounts : Slice solana_account_info.AccountInfo)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (lane : aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (verified : pair_forest.TerminalVerifiedV1) (image : Array U8 208#usize)
    (created : Option Usize) (initial out : List (Entry R))
    (h : terminalWrites accounts layout lane verified image created initial = .ok (.Ok (),out)) :
    ∃ la pa ma pi pw pe le ll pl ml,
      Slice.index_usize accounts 2#usize = .ok la ∧
      Slice.index_usize accounts pi = .ok pa ∧
      Slice.index_usize accounts layout.marker_index = .ok ma ∧
      pair_forest.terminal_page_write_v1 layout.page la.key lane.tree.root
        verified.authenticated.value.verified_afterstate = .ok (pi,pw,pe) ∧
      aspis_statement.pool_v1.pair_forest_accounts.POOL_V1_PAIR_FOREST_LANE_ACCOUNT_BYTES = .ok le ∧
      pair_forest.account_data_len_v1 la = .ok (.Ok ll) ∧
      pair_forest.account_data_len_v1 pa = .ok (.Ok pl) ∧
      pair_forest.created_or_account_data_len_v1 created ma = .ok (.Ok ml) ∧
      pair_forest.write_range_fits_v1 ll 0#usize le
        (Slice.len (Array.to_slice verified.next_lane_image)) = .ok true ∧
      pair_forest.root_page_write_fits_v1 pw pl = .ok true ∧
      pair_forest.write_range_fits_v1 ml 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Slice.len (Array.to_slice image)) = .ok true ∧
      account_write.write_account_data_v1 la 0#usize le
        (Array.to_slice verified.next_lane_image) = .ok (.Ok ()) ∧
      pair_forest.write_root_page_v1 pa pw = .ok (.Ok ()) ∧
      account_write.write_account_data_v1 ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) = .ok (.Ok ()) ∧
      fold u s v w before out = terminalWritePost w la pa ma le verified image pw
        (fold u s v w before initial) ∧
      ∃ priorLog, out = priorLog ++ [.WRITE ma 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice image) (.Ok ())] ∧
        fold u s v w before priorLog = rootPagePost w pa pw
          (w la 0#usize le (Array.to_slice verified.next_lane_image) (fold u s v w before initial))
```

### checked_write_fields

`docs/research/future-version/lean/refine/AspisMarkerWriteFold33.lean:175`. Classification and limits as above.

```lean
theorem checked_write_fields
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.write_range_fits_v1 len start stop (Slice.len bytes) = .ok true)
    (success : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, (post account start stop bytes before key).copied_owner = (before key).copied_owner ∧
      (post account start stop bytes before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length
```

### root_page_fields

`docs/research/future-version/lean/refine/AspisMarkerWriteFold33.lean:190`. Classification and limits as above.

```lean
theorem root_page_fields
    (post : WriteDataPostState)
    (boundary : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (write : pair_forest.RootPageWriteV1)
    (before : PhysicalAccountState) (len : Usize)
    (hlen : len.val = (before account.key).copied_data.deref.val.length)
    (fit : pair_forest.root_page_write_fits_v1 write len = .ok true)
    (h : pair_forest.write_root_page_v1 account write = .ok (.Ok ())) :
    ∀ key, (rootPagePost post account write before key).copied_owner = (before key).copied_owner ∧
      (rootPagePost post account write before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length
```

### terminal_post_fields

`docs/research/future-version/lean/refine/AspisMarkerWriteFold33.lean:247`. Classification and limits as above.

```lean
theorem terminal_post_fields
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
    (∀ key, (terminalWritePost post la pa ma le verified image pw before key).copied_owner =
      (before key).copied_owner ∧
      (terminalWritePost post la pa ma le verified image pw before key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length) ∧
    (∀ key, (rootPagePost post pa pw (post la 0#usize le (Array.to_slice verified.next_lane_image) before) key).copied_owner =
      (before key).copied_owner ∧
      (rootPagePost post pa pw (post la 0#usize le (Array.to_slice verified.next_lane_image) before) key).copied_data.deref.val.length =
      (before key).copied_data.deref.val.length)
```

### full_fold_marker

`docs/research/future-version/lean/refine/AspisMarkerFullFold33.lean:15`. Classification and limits as above.

```lean
theorem full_fold_marker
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
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo) (markerImage : Array U8 208#usize) (priorLog : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold unsigned signed verifier writePost before priorLog account.key).copied_data.deref.val.length = 208 ∧
      (fold unsigned signed verifier writePost before out account.key).copied_data.deref.val.length = 208 ∧
      ( (before account.key).copied_owner = account.owner →
        (fold unsigned signed verifier writePost before out account.key).copied_owner = program)
```

### root_marker_size

`docs/research/future-version/lean/refine/AspisMarkerFullFold33.lean:153`. Classification and limits as above.

```lean
theorem root_marker_size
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
    (VerifierAccepts : VerifierAcceptance) (response : InvocationSemantics)
    (verifier : InvocationPostState)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData
      (verifierInvocation VerifierAccepts response))
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame
      (verifierInvocation VerifierAccepts response) verifier)
    (execute : SignedCopyTwoSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyTwo execute)
    (frame : AspisContracts.RuntimeCpi.poolFrame execute signed)
    (writePost : WriteDataPostState)
    (writeBoundary : AspisContracts.AccountWriteBoundary.poolWriteData writePost)
    (root : Execution21)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (root.pre key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (out : List (Entry processor.SolanaPoolCpiRuntimeV1))
    (h : run solana program accounts data slot rent runtime [] = .ok ((.Ok (),after),out))
    (faithful : AspisContracts.RuntimeFaithful31 solana program accounts data slot rent runtime
      unsigned signed verifier writePost root)
    (success : root.RootSuccess) :
    ∃ (layout : pair_forest.PairForestSpendLayoutV1) (account : solana_account_info.AccountInfo)
      (markerImage : Array U8 208#usize) (priorLog : List (Entry processor.SolanaPoolCpiRuntimeV1)),
      Slice.index_usize accounts layout.marker_index = .ok account ∧
      out = priorLog ++ [.WRITE account 0#usize
        aspis_statement.pool_v1.nullifier_marker.POOL_V1_NULLIFIER_MARKER_ACCOUNT_BYTES
        (Array.to_slice markerImage) (.Ok ())] ∧
      (fold unsigned signed verifier writePost root.pre priorLog account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length = 208 ∧
      (root.post account.key).copied_data.deref.val.length ≠ 209 ∧
      ((root.pre account.key).copied_owner = account.owner →
        (root.post account.key).copied_owner = program ∧
        (root.post account.key).copied_data.deref.val.length = 208)
```

## Validation and reused evidence

P1-ACC-ROUND33-COMPILES.json retains all 22 attempts: target, full command, source revision/hash, exact LEAN_PATH, exit, scope wall time, time.log wall/RSS/swap, cap/admission and axioms output. Final clean X20 attempts:

| Target | Attempt | Exit | Wall | Peak RSS (KiB) | Swap |
|---|---|---:|---:|---:|---:|
| AspisMarkerCpiFold33 | cpi-3 | 0 | 0:15.94 | 4740356 | 0 |
| AspisMarkerPrepareFold33 | prepare-4 | 0 | 0:07.97 | 4679092 | 0 |
| AspisMarkerWriteFold33 | write-12 | 0 | 0:09.84 | 4729924 | 0 |
| AspisMarkerFullFold33 | full-3 | 0 | 0:08.71 | 4685880 | 0 |

Earlier failed elaborations, including their diagnostic sorryAx, are retained as failures and are not proof evidence. Each retry changed the source or repaired the missing named object. cpi-1 found the clean round-32 creation object still named `.olean.new`; its source hash was checked and the existing successful object promoted, without recompilation. No memory-killed job, increased limit, package-wide replay, arithmetic release gate, Aeneas or SBF rebuild ran. No unchanged full regression was repeated.

Resource deviation: prepare-1 overlapped write-4 for its 3.565-second scope (write-4 interval 1794932812.259105887..1794932850.002736723; prepare-1 interval 1794932836.281865294..1794932839.847287987), contrary to the one-scope-per-lane instruction. Both were 8-GiB capped with swap disabled. When detected, write-4 had already ended; an attempted TERM found no such process and signalled none. Later jobs were serialized by waiting for the preceding result. All launches checked HOLD absent and used FV_CAP_G=8, MemoryHigh=6 GiB, MemoryMax=8 GiB, MemorySwapMax=0, `-j1 -M7000 -DElab.async=false`. Host footprint was 227 MiB. No other owner's process was changed.

P1-ACC-ROUND33-EXTERNALS.json audits every final declaration: 20 theorem axiom sets, 56 mapped pinned external constants, zero unmapped, and only the accepted three kernel axioms plus pinned emitted externals. Each external carries its canonical/Rust name and trust row, reused from the historical maps. No new axiom is declared. P1-ACC-ROUND33-REUSE.json freshly hashes 1,029 unchanged sources, including both reused round-32 marker modules, and cites successful historical X20 receipts. These were reused, not replayed. The four raw emission hashes were freshly checked and match the brief. X20 path sha256 is `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`. The on-chain emission remains unchanged across the recorded client-side prover change, owner-approved.

P1-ACC-ROUND33-FINAL.json records the final source hashes, environment and pin checks; COLLECT.py collects receipts and performs the hash/axiom audit. Landing review is recorded separately in P1-ACC-ROUND33-LANDING.json. This is focused compilation against reused X20 dependencies, not a new coherent release rebuild or a security claim.

Explicitly out of scope: **adopting the row; other STATE invariants; vault conservation; the bound revision**. No wallet keys or account state were operated on.

Remaining blocker / next deliverable: justify AccountInfo.owner = physical root entry copied_owner for the actual source account slice, using an existing adopted metadata boundary or the same explicit entry observation STATE uses; then discharge the displayed implication to obtain the exact STATE owner/208 conjunction. The lengths, final WRITE predecessor and 209-byte exclusion are already proved over the full log and do not need replay unchanged.

Status: target not yet established.
