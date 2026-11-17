# P1-ACC round 32 — statements and limitations

**Requested MARKER-SIZE is not delivered. Status: target not yet established.**

Merged origin/future-version to `35f571aaf05fa8e5cc3d649a3df3fbe4a6f548ce` first and read the round-31 lead review and STATE-ROUND4-STATEMENTS.md.

The requested endpoint conclusion remains exactly:

```lean
(root.post account.key).copied_owner = program ∧
(root.post account.key).copied_data.deref.val.length = 208
```

STATE additionally needs its unchanged local MARKER-SIZE observation at the state immediately before the final marker WRITE:

```lean
(before account.key).copied_data.deref.val.length = 208
```

Neither conclusion has been assumed as a new contract or hidden in a structure. No complete terminal combined-fold invariant or 209-byte exclusion is claimed.

## Every new theorem, full statement and scope

### populated_copy

`docs/research/future-version/lean/refine/AspisMarkerSize32.lean:16`. Local source recheck: copied owner is program and copied length is 208. No root endpoint claim.

```lean
theorem populated_copy
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (copy : account_write.AccountCopyV1)
    (h : nullifier.recheck_pair_forest_nullifier_marker_copy_v1 program account copy =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    copy.copied_owner = program ∧ copy.copied_data.deref.val.length = 208
```

### populated_account

`docs/research/future-version/lean/refine/AspisMarkerSize32.lean:35`. Local source classifier and byte-read row: AccountInfo.owner is program and supplied snapshot data length is 208. Does not equate copied_owner with AccountInfo.owner.

```lean
theorem populated_account
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (before : PhysicalAccountState)
    (borrow : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (before key).copied_data.deref))
    (program : solana_pubkey.Pubkey) (account : solana_account_info.AccountInfo)
    (h : nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok .PopulateProgramOwnedZeroed)) :
    account.owner = program ∧ (before account.key).copied_data.deref.val.length = 208
```

### write_fields

`docs/research/future-version/lean/refine/AspisMarkerSize32.lean:59`. Local primitive consequence: every checked successful WRITE preserves all owners and data lengths. Bounds and successful primitive observation remain explicit.

```lean
theorem write_fields
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (account : solana_account_info.AccountInfo) (start stop : Usize) (bytes : Slice U8)
    (before : PhysicalAccountState)
    (hs : start.val ≤ stop.val) (hz : stop.val - start.val = bytes.val.length)
    (he : stop.val ≤ (before account.key).copied_data.deref.val.length)
    (success : account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())) :
    ∀ key, (post account start stop bytes before key).copied_owner = (before key).copied_owner ∧
      (post account start stop bytes before key).copied_data.deref.val.length =
        (before key).copied_data.deref.val.length
```

### seed_log_copy

`docs/research/future-version/lean/refine/AspisMarkerCreationFold32.lean:13`. Source-log fold consequence: final copy equals marker account in the actual seeded-creation log fold, including all prior funding/allocation calls.

```lean
theorem seed_log_copy
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed)
    (payer account base system : solana_account_info.AccountInfo)
    (seed : Str) (size : Usize) (owner : solana_pubkey.Pubkey) (seeds : Slice (Slice U8))
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (copy : account_write.AccountCopyV1) (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (trace : LoggedSeedCalls solana payer account base system seed size owner seeds runtime copy after calls)
    (before : PhysicalAccountState) :
    fold unsigned signed verifier writePost before (calls.map Entry.pool) account.key = copy
```

### created_marker_log_fields

`docs/research/future-version/lean/refine/AspisMarkerCreationFold32.lean:51`. Source-to-fold result for created=some only: actual creation log ends with program owner, 208 bytes, and shortcut n=208. Not full terminal log.

```lean
theorem created_marker_log_fields
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (execute : SignedCopyOneSemantics)
    (boundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne execute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (visible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState execute signed)
    (before : PhysicalAccountState)
    (runtime after : processor.SolanaPoolCpiRuntimeV1)
    (calls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent) (n : Usize)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 (logged solana)
      (runtime,[]) program master seeds account payer system planned rent =
      .ok (.Ok (ready,some n),(after,calls))) :
    let state := fold unsigned signed verifier writePost before (calls.map Entry.pool)
    (state account.key).copied_owner = program ∧
    (state account.key).copied_data.deref.val.length = 208 ∧ n.val = 208
```

### no_creation_recheck

`docs/research/future-version/lean/refine/AspisMarkerCreationFold32.lean:98`. Source helper: successful created=none reruns populated classifier. No physical-owner reconstruction claim.

```lean
theorem no_creation_recheck {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R) (r s : R)
    (program : solana_pubkey.Pubkey)
    (master account payer system : solana_account_info.AccountInfo)
    (seeds : Slice (Slice U8)) (planned ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (rent : solana_rent.Rent)
    (h : processor.create_pair_forest_nullifier_marker_if_needed_v1 inst r program master
      seeds account payer system planned rent = .ok (.Ok (ready,none),s)) :
    nullifier.classify_nullifier_marker_account_v1 program account =
      .ok (.Ok .PopulateProgramOwnedZeroed)
```

### owner_change_preserves_borrow

`docs/research/future-version/lean/refine/AspisMarkerEntryOwner32.lean:15`. Structural read-row test: changing only owners is invisible to the byte-borrow contract.

```lean
theorem owner_change_preserves_borrow
    (owner : solana_pubkey.Pubkey) (state : PhysicalAccountState)
    (read : AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (state key).copied_data.deref)) :
    AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
      (fun key => (withOwner owner state key).copied_data.deref) := read

/-- Total interpretation used only for the identifiability test. Its owner
projection preserves the predecessor's owner even outside checked bounds. -/
def ownerPreservingWrite (post : WriteDataPostState) : WriteDataPostState :=
  fun account start stop bytes before key =>
    { post account start stop bytes before key with copied_owner := (before key).copied_owner }

theorem owner_preserving_write_row
    (post : WriteDataPostState)
    (row : AspisContracts.AccountWriteBoundary.poolWriteData post) :
    AspisContracts.AccountWriteBoundary.poolWriteData (ownerPreservingWrite post)
```

### no_pool_fold_owner

`docs/research/future-version/lean/refine/AspisMarkerEntryOwner32.lean:45`. Structural fold induction for logs without Pool CPI entries. Verifier effect is identity; each WRITE preserves owner by definition of this test interpretation.

```lean
theorem no_pool_fold_owner {R : Type}
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (post : WriteDataPostState) (log : List (Entry R))
    (shape : log.all noPool = true) (before : PhysicalAccountState)
    (key : solana_pubkey.Pubkey) :
    (fold unsigned signed identityUnsigned (ownerPreservingWrite post) before log key).copied_owner =
      (before key).copied_owner
```

### entry_owner_not_identified

`docs/research/future-version/lean/refine/AspisMarkerEntryOwner32.lean:70`. Interface satisfier for any supplied successful actual combined log with no Pool entries. RootSuccess, endpoint proposal, verifier writable frame and write row hold with arbitrary physical entry/final owner. Does not establish joint actual-runtime validity, successful fixture existence, or a counterexample with entry-owner reconstruction. Does not establish the positive requested target is false.

```lean
theorem entry_owner_not_identified {R : Type}
    (inst : processor.PoolCpiRuntimeV1 R)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (slot : U64) (rent : solana_rent.Rent) (r s : R)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (post : WriteDataPostState)
    (writeRow : AspisContracts.AccountWriteBoundary.poolWriteData post)
    (invoke : InvocationSemantics)
    (entry : PhysicalAccountState) (owner key : solana_pubkey.Pubkey)
    (log : List (Entry R)) (shape : log.all noPool = true)
    (ix : solana_instruction.Instruction) (signers : List solana_pubkey.Pubkey)
    (success : run inst program accounts data slot rent r [] = .ok ((.Ok (),s),log)) :
    ∃ (writePost : WriteDataPostState) (root : Execution21),
      AspisContracts.AccountWriteBoundary.poolWriteData writePost ∧
      AspisContracts.RuntimeCpi.poolInvokeFrame invoke identityUnsigned ∧
      AspisContracts.RuntimeFaithful31 inst program accounts data slot rent r
        unsigned signed identityUnsigned writePost root ∧
      root.RootSuccess ∧
      (∀ k, (root.pre k).copied_data = (entry k).copied_data) ∧
      (root.pre key).copied_owner = owner ∧ (root.post key).copied_owner = owner
```

## Hypothesis inventory and entry observation

All assertion hypotheses of the positive local lemmas are printed in full above. `eqRow`, `clone`, `boundary`, `visible`, `borrow`, and `row` are existing Prop-valued contracts for SdkTypeModels, S2TrustedSdkBorrow, RuntimeCpi and AccountWriteBoundary. All `h`, `success`, `trace`, `hs`, `hz`, `he` premises are local primitive/source observations or caller bounds, not a completed root theorem. `trace` is the existing LoggedSeedCalls relation derived from source evaluation, not an added runtime axiom. These local helper preconditions are not represented as discharge of the whole requested theorem.

For the structural owner test, `shape` restricts the supplied actual log to no Pool CPI records; it allows the verifier and all WRITEs. `success` is the actual combined source run, unchanged. The unsigned/signed post functions are arbitrary data and unused in this log branch. The verifier interpretation is identity, which satisfies any writable-set frame. `writeRow` remains an existing write-row hypothesis. The synthetic root is not asserted validator-valid. Arbitrary chosen owner is a witness parameter, not a source owner modification. The byte-borrow row transfers unchanged to `withOwner` by owner_change_preserves_borrow. Other source library contract facts can remain unchanged; no full joint physical runtime satisfiability audit is claimed.

The existing adopted `poolTryBorrowDataBytes` contract constrains only data bytes. `RuntimeFaithful31` constrains the root post to the fold over root pre and contains no entry metadata reconstruction. The existing STATE terminal_admission theorem separately assumes `ownerRead : ∀ i account, Slice.index_usize accounts i = .ok account → account.owner = (state account.key).copied_owner`. No corresponding declared adopted entry-owner contract was found. This observation is not silently added to the requested target. A clarification requesting whether to use that same entry observation was sent; no answer has been incorporated.

This entry-owner gap is additional to unfinished full source-log composition: verifier frame, optional settlement disjointness and the checked final write sequence still need to be joined to the actual terminal combined fold for both branches. The interface test does not justify calling the positive target false on actual validator states.

## Validation

P1-ACC-ROUND32-COMPILES.json retains every attempt, exact target/command/LEAN_PATH, source revision/hash, exit, wall, RSS, swap, cap/admission and axioms output. Final marker-4, creation-5 and owner-3 are clean X20 exit-0 receipts. creation-5 was required because the imported marker module changed after creation-4; it is not a repeated unchanged full regression. Missing STATE objects in the initial marker-1 import were resolved by using already available lane-owned dependencies. Failed elaboration output is retained and does not count as proof evidence.

P1-ACC-ROUND32-EXTERNALS.json audits all ten final declarations against the unchanged pinned external maps from round 31. Only the accepted three kernel axioms and pinned emitted externals occur in successful final output. No new axiom or trust row is adopted. P1-ACC-ROUND32-REUSE.json freshly checks 1027 unchanged source hashes and cites their historical receipts; those files were not replayed.

All four raw emission hashes match the brief. X20 path hash: `f28195e431e4c69c36aa6f03f01f310be8956cdeceb2175c9ea8447e482ca0c2`. Host footprint: 220 MiB. Every compile checked HOLD absent, used FV_CAP_G=8 and -j1 -M7000 -DElab.async=false, MemoryHigh=6 GiB, MemoryMax=8 GiB and MemorySwapMax=0, with no concurrent lane build. No package replay, Rust/Aeneas/SBF rebuild, key cleanup or account operation occurred.

Explicitly out of scope: **adopting the row; other STATE invariants; vault conservation; the bound revision**.

Next required deliverable remains the full conditional MARKER-SIZE theorem in the exact STATE endpoint/prewrite forms, including every combined-log entry and an explicit 209-byte exclusion. Current branch is incomplete for that deliverable.

Status: target not yet established.
