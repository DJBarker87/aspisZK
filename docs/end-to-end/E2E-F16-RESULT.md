# M-F1-6 (`checkpoint_tree_sequence_invariant`) — Formal Proof Report (`gm-e2ef16`)

- **Branch**: `codex/e2e-f16-20261209` (pushed to `archive` only)
- **Merged base pin**: `f8885630f3c` (pin of 9 Dec 2026: Rust `61f7a4126a5`, `build/proofs/selection/SELECTION-PIN-NEXT.tsv`, 10,207 modules)
- **Sealed precompiled objects (read-only)**: `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (environment in `OFFLOADS/pnland-ed79a5b0bb9/stage/ENVIRONMENT.txt`)
- **Build host**: `BUILD_USER@BUILD_HOST`, capped `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, `lean -M 7000`, separate output directory prepended to `LEAN_PATH`
- **Target**: `docs/end-to-end/E2E-SCOPE.md` row **M-F1-6 (`checkpoint_tree_sequence_invariant`)**
- **Status**: `ROOTS=PROVED`, `LEAVES=PROVED`, `NONVACUOUS=YES`
- **Discipline**: 0 `sorry`, 0 new `axiom`, 0 `native_decide`, 0 `maxHeartbeats` raises, 0 edits to frozen `pnland` modules, 0 single-snapshot all-states quantifiers (`PoolBorrowCarried` + per-root `EntryData` everywhere, following the binding `gm-dsinv5` repair).

---

## 1. Executive Summary

Over any committed Solana transaction sequence `ts` (`Transactions13` starting from a pre-init state and a Pool initialised by `AS8I` `initialize`), reusing the `gm-dsinv5`-repaired `Transactions13` / `Thread21` / `PoolBorrowCarried` + per-root `EntryData` framework on the real `AspisX2` state layout (192 B `ASC8` checkpoints, 384 B `ASM8` master, 768 B `ASL8` 8-lane incremental depth-20 trees, 8256 B `ASPR` root-history pages, 208 B `ASNM` nullifier markers), we proved all three layers of M-F1-6:

1. **Part (1) — ROOTS (`E2ECheckpointRootInvariant.lean`)**:
   - **`checkpoint_root_sequence_invariant`** and **`checkpoint_root_sequence_invariant_from_initialize`**: Every anchor root `(anchor_root, anchor_sequence)` accepted by any committed terminal root (`ASQ8`: `PrivateTransfer` or `Withdrawal`, SPL or native SOL) targeting `master` in `ts` equals the exact 8-lane global root `pool_v1_pair_forest_global_root_v1` (`= forestSuperRoot poolCompress laneRoots`) recorded by a strictly earlier committed `AS8C` `checkpoint` instruction in `ts` (`txIdx < i ∨ (txIdx = i ∧ rootIdx < j)`), whose 8 lane accounts all decoded as Pool-owned `ASL8` lane accounts in that checkpoint's pre-state.
   - Covers all 4 Pool handlers (`AS8I` `initialize` SPL/native, `AS8D` `deposit` SPL/native, `AS8C` `checkpoint`, `ASQ8` `terminal` `PrivateTransfer`/`Withdrawal` SPL/native), arbitrary non-Pool root calls (with nested Pool CPIs rejected by adopted `RuntimePoolNestedOutcome15`), and failed/rolled-back transactions (`FailedTransactionRow43`).
2. **Part (2) — LEAVES & MULTISET BINDING (`E2EMerkleForestModel.lean`, `E2ELeafTreeCore.lean`, `E2ELeafProvenanceInvariant.lean`)**:
   - **`checkpoint_tree_sequence_invariant`**: Every accepted terminal anchor root in `initTx :: rest` is backed by a strictly earlier committed `AS8C` checkpoint snapshot `snap` whose global root equals the exact 8-lane depth-20 Merkle forest root `forestGlobalRoot poolCompress poolEmptyLeaf snap.snap.laneLeaves`, AND every leaf `leaf ∈ snap.snap.laneLeaves lane` was inserted by a strictly earlier committed `AS8D` deposit (SPL or native) or committed `ASQ8` terminal output (`PrivateTransfer` or `Withdrawal`, SPL or native) in `initTx :: rest`.
   - Attach both deterministic CR consequences:
     - **Multiset-binding dichotomy**: any alternative 8-lane forest `altLeaves` matching the accepted anchor root either has the **exact same non-empty leaf multiset** (`forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves = forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves`), or yields an explicit Poseidon2 compression collision (`HasCompressionCollision poolCompress`).
     - **Depth-24 note-inclusion path corollary**: any note commitment `note` with a valid depth-24 Merkle path to the accepted anchor root is either a child of a pair leaf in `snap.snap.laneLeaves` (`idx < 2^20`), or yields a Poseidon2 compression collision.
3. **Part (3) — COMPUTATIONAL POSEIDON2 CR BOUND (`E2ELeafProvenanceInvariant.lean`)**:
   - **`checkpoint_tree_sequence_invariant_with_p2cr`**: Under the adopted (9 Dec 2026) computational Poseidon2 collision-resistance assumption `Poseidon2CRBound prob poolCompress Q_P poseidon2BirthdayBound collFound` against a query-bounded adversary making at most `Q_P` Poseidon2 compression evaluations, the probability that an adversary produces an accepted anchor root together with a colliding alternative 8-lane leaf forest of distinct non-empty leaf multiset is bounded by:
     - `prob BadMultisetEvent ≤ poseidon2BirthdayBound Q_P = Q_P^2 / (2 * (2^31 - 1)^8)`
     - `prob BadMultisetEvent ≤ Q_P^2 / 2^248`
     - For `Q_P ≤ 2^100`: `prob BadMultisetEvent ≤ Q_P / 2^148` (yielding `≤ 2^-48` at `Q_P = 2^100` — 48 bits headroom below the 100-bit D4 target — and `≤ 2^-88` quadratic / `≤ 2^-68` linear at `Q_P = 2^80`).
4. **Non-Vacuity & Changing-State Consistency (`E2EF16NonVacuityAudit.lean`)**:
   - Concrete runtime post-states (`concreteWritePost`, `idInvokePost`, `idSignedPost`, `emptyPreState`) proving `poolWriteData`, `poolFrame12`, `PoolCpiOwnerWriteRow`, `ForeignZeroAssignCpi`, `poolInvokeFrame`, `PreInitNoCheckpoints`, `PreInitClean` with zero axioms.
   - `carried_borrow_f16_changing_state_consistent`: proves `PoolBorrowCarried` + per-root `EntryData` holds simultaneously across two threaded roots (`Thread21 [root1, root2] s1 s2`) where Pool account bytes genuinely mutate (`[1#u8] ≠ [2#u8]`).
   - Lean non-vacuity witnesses instantiating **all three headlines** with non-trivial conclusions (`nonvacuity_headline1_checkpoint_roots`, `nonvacuity_headline2_checkpoint_tree_leaves`, `nonvacuity_headline3_p2cr_bound`, `nonvacuity_headline3_positive_mass`), plus unconditional concrete Merkle-forest (`nonvacuity_merkle_forest_concrete_1leaf`) and rational arithmetic (`p2cr_numeric_concrete_bounds`) checks.
5. **Re-verification of existing end-to-end modules on `f8885630f3c`**:
   - All 5 pre-existing modules (`E2ERequestCodecBridge`, `E2EVerifierSoundness`, `E2ESplCustodyBridge`, `E2ENativeDebitsJoin`, `E2EAudit`) were updated for the 9 Dec pin's removed contract premises and re-compiled cleanly (`EXIT=0`, `SWAP=0`) against `OFFLOADS/pnland-ed79a5b0bb9/stage/objects`.

---

## 2. Real Rust & `AspisX2` State Layout Covered

All theorems are stated directly on the real Rust (`programs/aspis-pool/src/pair_forest*.rs`) and Aeneas-translated (`AspisX2`) Pool state layout:

| Account Type | Magic (`bytes[0..4]`) | Byte 2 | Size | Role in M-F1-6 |
| --- | --- | --- | --- | --- |
| Pair-forest Master (`PoolV1PairForestMasterV1`) | `ASM8` (`[65, 83, 77, 56]`) | `77` (`'M'`) | 384 B | Pool identity (`asset_mint`, `deployment_domain`, `is_native`), `latest_checkpoint_sequence`, `latest_global_root`, `bump` |
| Pair-forest Lane (`PoolV1PairForestLaneStateV1`) | `ASL8` (`[65, 83, 76, 56]`) | `76` (`'L'`) | 768 B | 8 lanes (`lane_id ∈ Fin 8`), `master` bytes at `[40..72)`, `bump` at `[72]`, depth-20 incremental pair-leaf Merkle tree (`next_leaf_index < 2^20`, `root`, 20-entry `frontier`) |
| Pair-forest Checkpoint (`PoolV1PairForestCheckpointV1`) | `ASC8` (`[65, 83, 67, 56]`) | `67` (`'C'`) | 192 B | Immutable checkpoint account written by `AS8C` (`master`, `checkpoint_sequence`, `global_root = pool_v1_pair_forest_global_root_v1 lane_roots`); read & validated by `ASQ8` terminal |
| Root-history Page (`PoolV1RootPageV1`) | `ASPR` (`[65, 83, 80, 82]`) | `80` (`'P'`) | 8256 B | Append-only per-lane root history page (`OneRootPrefix` / `TwoRootPrefix` / `AppendOne`) |
| Nullifier Marker (`PoolV1NullifierMarkerV1`) | `ASNM` (`[65, 83, 78, 77]`) | `78` (`'N'`) | 208 B | One-time nullifier marker written by `ASQ8` terminal |

**Tree geometry**:
- Leaf digest: `Digest12 = Array M31 8#usize` (8 Mersenne-31 field elements, `p = 2^31 - 1`).
- Compression function: `poolCompress := totalize(aspis_statement.pool_v1.format.pool_v1_tree_parent)` (Poseidon2 16→8 compression; exact symbolic match on all canonical inputs via `poolCompress_spec`).
- Empty note leaf: `zeroDigest = Array.repeat 8#usize M31.ZERO = chain3 0`.
- Empty pair leaf: `poolEmptyLeaf = chain3 1 = poolCompress zeroDigest zeroDigest` (bridged symbolically to the frozen `AspisPoolHashChainCertified3.checked_chain_nat3` and `POOL_V1_PAIR_EMPTY_ROOTS` table with zero large kernel reductions).
- Each of the 8 lanes holds a depth-20 incremental Merkle tree of pair leaves (capacity `2^20` pair leaves per lane):
  - `AS8D` `deposit` appends `single_output(commitment)` (`poolCompress commitment zeroDigest`) into lane `pool_v1_pair_forest_deposit_lane_v1(commitment) ∈ Fin 8`.
  - `ASQ8` `terminal` appends `poolCompress recipient_commitment change_commitment` (`PrivateTransfer`) or `poolCompress change_commitment zeroDigest` (`Withdrawal`) into `inputs.output_lane ∈ Fin 8`.
- `AS8C` `checkpoint` reads all 8 live `ASL8` lane accounts and hashes their 8 roots with a 3-level binary super-tree (`forestSuperRoot poolCompress`, equal to `pool_v1_pair_forest_global_root_v1`), giving an overall depth-24 note tree (`1` pair level + `20` lane levels + `3` super-tree levels = `24`).
- Cross-account write non-interference is proved strictly from byte-length and magic-byte separation (`192 ≠ 384 ≠ 768 ≠ 8256 ≠ 208`, byte 2 ∈ `{67, 77, 76, 80, 78}`) plus `HasMasterLaneHeader` (`len = 768 ∧ byte[2] = 76 ∧ bytes[40..72) = masterBytes`) and adopted `SdkTypeModels.poolPubkeyBytes` (for multi-Pool separation, zero PDA-collision axiom needed!).

---

## 3. Verbatim Lean Headline Statements

### 3.1 Headline 1a — `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant`
(`proofs/end-to-end/E2ECheckpointRootInvariant.lean:3409–3452`)

```lean
theorem checkpoint_root_sequence_invariant
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (ts : List ObservedTransaction13) (before after : PhysicalAccountState)
    (hSeq : Transactions13 ts before after)
    (hNoPre : PreInitNoCheckpoints pool masterBytes before)
    (hClass : ∀ t ∈ ts, TxClassF16 pool system cellBytes u s v w t) :
    ∀ (i : Nat) (hi : i < ts.length),
      (ts[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < (ts[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        ((ts[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts ((ts[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts ((ts[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (prov : CheckpointProvenance pool master ts),
          (prov.txIdx < i ∨ (prov.txIdx = i ∧ prov.rootIdx < j)) ∧
          prov.ckpt.globalRoot = terminalAnchorRoot inputs.request ∧
          prov.ckpt.checkpointSeq = terminalAnchorSeq inputs.request
```

### 3.2 Headline 1b — `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant_from_initialize`
(`proofs/end-to-end/E2ECheckpointRootInvariant.lean:3583–3640`)

```lean
theorem checkpoint_root_sequence_invariant_from_initialize
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (boxFromVec : BoxArrayFromVec8 aspis_statement.pool_v1.pair_forest_accounts.PoolV1PairForestLaneStateV1)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hSeq : Transactions13 (initTx :: rest) before after)
    (hNoPre : PreInitNoCheckpoints pool masterBytes before)
    (hInitCommitted : initTx.1.committed = true)
    (hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1)
    (hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after)
    (hInitRoot : ∀ r ∈ initTx.1.instructions,
      r.RootSuccess ∧
      ∃ accounts data rent r0 r1 log,
        initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), r1), log) ∧
        DataOwnerFaithfulLogs
          (fun l => ∃ st, initializeTrace solana pool accounts data rent r0 [] = .ok ((.Ok (), st), l))
          u s v w r ∧
        WriteLogInBounds u s v w r.pre log ∧
        EntryOwner8 accounts r.pre ∧
        AspisContracts.EntryData cellBytes accounts r)
    (hRestClass : ∀ t ∈ rest, TxClassF16 pool system cellBytes u s v w t) :
    ∀ (i : Nat) (hi : i < (initTx :: rest).length),
      ((initTx :: rest)[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (((initTx :: rest)[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (prov : CheckpointProvenance pool master (initTx :: rest)),
          (prov.txIdx < i ∨ (prov.txIdx = i ∧ prov.rootIdx < j)) ∧
          prov.ckpt.globalRoot = terminalAnchorRoot inputs.request ∧
          prov.ckpt.checkpointSeq = terminalAnchorSeq inputs.request
```

### 3.3 Headline 2 — `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant`
(`proofs/end-to-end/E2ELeafProvenanceInvariant.lean:4575–4648`)

```lean
theorem checkpoint_tree_sequence_invariant
    (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (hMasterBytes : solana_pubkey.Pubkey.to_bytes master = .ok masterBytes)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (boxFromVec : BoxArrayFromVec8 Lane12)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (invoke : InvocationSemantics)
    (verifierBoundary : AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke)
    (cellBytes : PoolCellBytes)
    (carried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (builders : SystemBuilders12)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (ownerRow : PoolCpiOwnerWriteRow pool u s v)
    (zeroAssign : ForeignZeroAssignCpi pool u s v)
    (verifierFrame : AspisContracts.RuntimeCpi.poolInvokeFrame invoke v)
    (writeData : AspisContracts.AccountWriteBoundary.poolWriteData w)
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 w)
    (initTx : ObservedTransaction13) (rest : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hSeq : Transactions13 (initTx :: rest) before after)
    (hClean : PreInitClean pool masterBytes before)
    (initRoot : Execution21) (initTail : List Execution21)
    (hInitCommitted : initTx.1.committed = true)
    (hInitPreprocess : AspisContracts.RUNTIME_CUSTODY21.preprocess13 system initTx.1)
    (hInitInsts : initTx.1.instructions = initRoot :: initTail)
    (hInitThread : Thread21 initTx.1.instructions initTx.1.entry initTx.1.after)
    (initAccounts : Slice solana_account_info.AccountInfo) (initData : Slice U8)
    (initRent : solana_rent.Rent) (initR0 initR1 : Unit) (initLog : List (Entry Unit))
    (hInitSucc : initRoot.RootSuccess)
    (hInitTrace : initializeTrace solana pool initAccounts initData initRent initR0 [] = .ok ((.Ok (), initR1), initLog))
    (hInitFaithful : DataOwnerFaithfulLogs
      (fun l => ∃ st, initializeTrace solana pool initAccounts initData initRent initR0 [] = .ok ((.Ok (), st), l))
      u s v w initRoot)
    (hInitBounds : WriteLogInBounds u s v w initRoot.pre initLog)
    (hInitCopy : InitializeCreatedCopyFaithful pool u s v w initAccounts initData initRent initR0 initR1 initLog initRoot.pre)
    (hInitMasterKey : ∃ a0, Slice.index_usize initAccounts 0#usize = .ok a0 ∧ a0.key = master)
    (hInitTailRoots : ∀ r ∈ initTail, RootClassF16 pool cellBytes u s v w r ∧ TerminalRootAppendSound pool masterBytes r)
    (hRestClass : ∀ t ∈ rest, TxClassF16 pool system cellBytes u s v w t)
    (hRestAppend : ∀ t ∈ rest, t.1.committed = true →
      ∀ r ∈ t.1.instructions, TerminalRootAppendSound pool masterBytes r) :
    ∀ (i : Nat) (hi : i < (initTx :: rest).length),
      ((initTx :: rest)[i]'hi).1.committed = true →
      ∀ (j : Nat) (hj : j < ((initTx :: rest)[i]'hi).1.instructions.length)
        (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
        (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit))
        (inputs : pair_forest.TerminalInputsV1),
        (((initTx :: rest)[i]'hi).1.instructions[j]'hj).RootSuccess →
        run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
        EntryOwner8 accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj).pre →
        AspisContracts.EntryData cellBytes accounts (((initTx :: rest)[i]'hi).1.instructions[j]'hj) →
        pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
        terminalPoolBytes inputs.request = masterBytes →
        ∃ (snap : LeafProvenanceSnapshot pool master masterBytes (initTx :: rest)),
          (snap.txIdx < i ∨ (snap.txIdx = i ∧ snap.rootIdx < j)) ∧
          snap.snap.globalRoot = terminalAnchorRoot inputs.request ∧
          snap.snap.checkpointSeq = terminalAnchorSeq inputs.request ∧
          (∀ altLeaves : Fin 8 → List Digest12,
            forestGlobalRoot poolCompress poolEmptyLeaf altLeaves = terminalAnchorRoot inputs.request →
            forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves =
              forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves ∨
            HasCompressionCollision poolCompress) ∧
          (∀ (note : Digest12) (path : Fin 24 → Bool × Digest12),
            merklePathFold poolCompress note 24 path = terminalAnchorRoot inputs.request →
            (∃ (lane : Fin 8) (idx : Nat), idx < 2 ^ 20 ∧
              ∃ sib, poolCompress note sib = (snap.snap.laneLeaves lane).getD idx poolEmptyLeaf ∨
                     poolCompress sib note = (snap.snap.laneLeaves lane).getD idx poolEmptyLeaf) ∨
            HasCompressionCollision poolCompress)
```

### 3.4 Headline 3 — `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant_with_p2cr`
(`proofs/end-to-end/E2ELeafProvenanceInvariant.lean:4978–4995`)

```lean
theorem checkpoint_tree_sequence_invariant_with_p2cr
    {Ω : Type}
    (prob : (Ω → Prop) → ℚ) (Q_P : Nat)
    (collFound : Ω → Prop)
    (hCR : Poseidon2CRBound prob poolCompress Q_P poseidon2BirthdayBound collFound)
    (BadMultisetEvent : Ω → Prop)
    (hBadImpliesColl : ∀ ω, BadMultisetEvent ω →
      ∃ (pool token system master : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
        (ts : List ObservedTransaction13)
        (snap : LeafProvenanceSnapshot pool master masterBytes ts)
        (altLeaves : Fin 8 → List Digest12),
        forestGlobalRoot poolCompress poolEmptyLeaf altLeaves = snap.snap.globalRoot ∧
        forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves ≠
          forestNonEmptyLeafMultiset poolEmptyLeaf snap.snap.laneLeaves ∧
        collFound ω) :
    prob BadMultisetEvent ≤ poseidon2BirthdayBound Q_P ∧
    prob BadMultisetEvent ≤ ((Q_P : ℚ) ^ 2) / (2 : ℚ) ^ 248 ∧
    (Q_P ≤ 2 ^ 100 → prob BadMultisetEvent ≤ (Q_P : ℚ) / (2 : ℚ) ^ 148)
```

---

## 4. Verbatim Lean Non-Vacuity & Changing-State Consistency Theorems

All proved in `proofs/end-to-end/E2EF16NonVacuityAudit.lean`:

1. **`carried_borrow_f16_changing_state_consistent`** (lines 253–278) — changing-state consistency of `PoolBorrowCarried` + per-root `EntryData` across genuine byte mutation (`[1#u8] ≠ [2#u8]`):
   ```lean
   theorem carried_borrow_f16_changing_state_consistent
       (pool master : solana_pubkey.Pubkey)
       (a1 a2 : solana_account_info.AccountInfo)
       (hKey1 : a1.key = master) (hKey2 : a2.key = master)
       (hDistinctCells : a1.data ≠ a2.data)
       (hSdkBorrow : ∀ (a : solana_account_info.AccountInfo)
           (guard : core.cell.Ref (Slice U8))
           (release : core.result.Result (core.cell.Ref (Slice U8)) solana_program_error.ProgramError → Unit)
           (bytes : Slice U8),
           solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release) →
           core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
           bytes = (if a.data = a1.data then Slice.from [1#u8] (by scalar_tac) else Slice.from [2#u8] (by scalar_tac))) :
       let v1 : alloc.vec.Vec U8 := alloc.vec.Vec.from [1#u8] (by scalar_tac)
       let v2 : alloc.vec.Vec U8 := alloc.vec.Vec.from [2#u8] (by scalar_tac)
       let s1 : PhysicalAccountState := fun _ => { copied_owner := pool, copied_lamports := 0#u64, copied_data := v1 }
       let s2 : PhysicalAccountState := fun _ => { copied_owner := pool, copied_lamports := 0#u64, copied_data := v2 }
       let cellBytes : PoolCellBytes := fun c =>
         if c = a1.data then Slice.from [1#u8] (by scalar_tac) else Slice.from [2#u8] (by scalar_tac)
       let root1 : Execution21 := mkRootCall pool (Slice.from [a1] (by scalar_tac)) s1 s2
       let root2 : Execution21 := mkRootCall pool (Slice.from [a2] (by scalar_tac)) s2 s2
       AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes ∧
       AspisContracts.EntryData cellBytes (Slice.from [a1] (by scalar_tac)) root1 ∧
       AspisContracts.EntryData cellBytes (Slice.from [a2] (by scalar_tac)) root2 ∧
       Thread21 [root1, root2] s1 s2 ∧
       (root1.pre master).copied_data.deref ≠ (root2.pre master).copied_data.deref
   ```
   - *Relative to*: explicit SDK return equation `hSdkBorrow` for `try_borrow_data`/`deref` on the opaque frozen Aeneas `AccountInfo` cells `a1, a2`.

2. **`nonvacuity_merkle_forest_concrete_1leaf`** (lines 327–339) — **unconditional** (0 SDK axioms, `[propext, choice, Quot.sound]` only):
   ```lean
   theorem nonvacuity_merkle_forest_concrete_1leaf :
       let leaf0 : Digest12 := chain3 0
       let t0 : IncrTree Digest12 20 := emptyIncrTree poolCompress poolEmptyLeaf 20
       let t1 : IncrTree Digest12 20 := incrAppend poolCompress poolEmptyLeaf t0 leaf0
       let leaves : Fin 8 → List Digest12 := fun i => if i = ⟨0, by decide⟩ then [leaf0] else []
       IncrTreeValid poolCompress poolEmptyLeaf t1 [leaf0] ∧
       t1.nextIdx = 1 ∧
       (∀ altLeaves : Fin 8 → List Digest12,
         forestGlobalRoot poolCompress poolEmptyLeaf altLeaves =
           forestGlobalRoot poolCompress poolEmptyLeaf leaves →
         forestNonEmptyLeafMultiset poolEmptyLeaf altLeaves =
           forestNonEmptyLeafMultiset poolEmptyLeaf leaves ∨
         HasCompressionCollision poolCompress)
   ```

3. **`nonvacuity_headline1_checkpoint_roots`** (lines 366–434) — concrete 3-tx sequence `[initTx, ckTx, termTx]` threaded via `concreteWritePost` from `emptyPreState system`, instantiating Headline 1 at `(i = 2, j = 0)` and extracting a non-trivial `CheckpointProvenance` with `prov.txIdx < 2`, `prov.ckpt.globalRoot = terminalAnchorRoot termInputs.request`, and `prov.ckpt.checkpointSeq = terminalAnchorSeq termInputs.request`.
   - *Discharged concretely (not assumed)*: `Transactions13`, `PreInitNoCheckpoints`, `preprocess13`, `Thread21`, `DataOwnerFaithfulLogs` (init & ck), `DataOwnerFaithfulTerminal` (term), `PoolCpiOwnerWriteRow`, `ForeignZeroAssignCpi`, `poolInvokeFrame`, `poolWriteData`, `poolFrame12`, `TxClassF16`.
   - *Relative to (explicitly stated in signature)*: adopted SDK contracts (`eqRow`, `bytesRow`, `clone`, `metas`, `invoke`, `verifierBoundary`, `boxFromVec`, `carried`, `builders`, `systemId`, `tokenId`, `hMasterBytes`, `hPoolNeSys`, `hPoolNeTok`) and concrete per-root trace/bounds/entry-data witnesses (`hInitTrace`, `hInitBounds`, `hInitEO`, `hInitED`, `hCkTrace`, `hCkBounds`, `hCkEO`, `hCkED`, `hTermTrace`, `hTermBounds`, `hTermEO`, `hTermED`, `hTermLoad`, `hTermTgt`).

4. **`nonvacuity_headline2_checkpoint_tree_leaves`** (lines 511–609) — concrete 4-tx sequence `[initTx, depTx, ckTx, termTx]` covering all 4 Pool handlers (`AS8I`, `AS8D`, `AS8C`, `ASQ8`), threaded via `concreteWritePost` from `emptyPreState system`, instantiating Headline 2 at `(i = 3, j = 0)` and extracting a non-trivial `LeafProvenanceSnapshot` with `snap.txIdx < 3`, earlier committed provenance for every leaf, deterministic CR multiset-binding dichotomy, and depth-24 path corollary.
   - *Discharged concretely (not assumed)*: `Transactions13`, `PreInitClean`, `preprocess13`, `Thread21`, `DataOwnerFaithfulLogs` (init, dep, ck), `DataOwnerFaithfulTerminal` (term), `PoolCpiOwnerWriteRow`, `ForeignZeroAssignCpi`, `poolInvokeFrame`, `poolWriteData`, `poolFrame12`, `TxClassF16`.
   - *Relative to (explicitly stated in signature)*: adopted SDK contracts plus concrete per-root trace/bounds/copy/entry/append witnesses (`hInitTrace`..`hTermTgt`, `hInitCopy`, `hInitMasterKey`, `hAppendSound`).

5. **`p2cr_numeric_concrete_bounds`**, **`nonvacuity_headline3_p2cr_bound`**, and **`nonvacuity_headline3_positive_mass`** (lines 687–785):
   - `p2cr_numeric_concrete_bounds` and `nonvacuity_headline3_p2cr_bound` are **100% unconditional** (0 SDK/execution hypotheses): instantiate Headline 3 on `Ω = Unit` at `Q_P = 2^80 ≤ 2^100`, deriving `prob BadMultisetEvent ≤ poseidon2BirthdayBound (2^80) ≤ 1 / 2^88` and `≤ 1 / 2^68`, plus `poseidon2BirthdayBound (2^100) ≤ 1 / 2^48`.
   - `nonvacuity_headline3_positive_mass` instantiates Headline 3 with strictly positive event mass `prob BadMultisetEvent = 1 / 2^200 > 0` on `Ω = Bool` whenever a collision witness and snapshot exist.

---

## 5. Complete Hypothesis Classification Table

Every premise across all three headlines is classified honestly below. No unadopted hypothesis is ever claimed adopted.

| Hypothesis / Row | Classification | Where Used | Notes / Coordination |
| --- | --- | --- | --- |
| `AspisContracts.SdkTypeModels.poolPubkeyEq` | **Adopted** (main) | H1, H2 | `Pubkey::eq` agrees with Lean `=` |
| `AspisContracts.SdkTypeModels.poolPubkeyBytes` | **Adopted** (main) | H1, H2 | `Pubkey::to_bytes` / `new_from_array` inverse; eliminates any PDA-uniqueness axiom across distinct Pools |
| `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried` | **Adopted** (main / `gm-dsinv5`) | H1, H2 | Per-cell carried borrow, NO physical state parameter |
| `AspisContracts.EntryData` | **Adopted** (main / `gm-dsinv5`) | H1, H2 | Per-root entry-slice data equality (`cellBytes a.data = (root.pre a.key).copied_data.deref`) |
| `EntryOwner8` | **Adopted** (main) | H1, H2 | Per-root entry-slice owner equality (`(root.pre a.key).copied_owner = a.owner`) |
| `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` | **Adopted** (main) | H1, H2 | `AccountInfo::clone` preserves fields |
| `AspisContracts.SdkInstructionBuilders.poolAccountMeta` | **Adopted** (main) | H1, H2 | `AccountMeta::new` / `new_readonly` |
| `AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData` | **Adopted** (main) | H1, H2 | Verifier CPI return-data boundary |
| `AspisContracts.RuntimeCpi.poolInvokeFrame` | **Adopted** (main) | H1, H2 | Non-writable accounts untouched by unsigned CPI (verifier CPI is read-only on Pool accounts) |
| `AspisContracts.AccountWriteBoundary.poolWriteData` | **Adopted** (main) | H1, H2 | Exact byte-range patch semantics of `write_account_data_v1` |
| `AspisContracts.AccountWriteBoundary.poolFrame12` | **Adopted** (main) | H1, H2 | `write_account_data_v1` frame on keys `≠ a.key` |
| `SystemBuilders12` | **Adopted** (main) | H1, H2 | System program instruction builders (`create_account`, `allocate`, `assign`, `transfer`, `*_with_seed`) |
| `BoxArrayFromVec8` | **Adopted** (main) | H1, H2 | `Vec::into_boxed_slice` + `TryFrom<Box<[T]>>` for `[T; 8]` |
| `PoolCpiOwnerWriteRow` / `AtomPoolOwnerWrite` | **Adopted** (8 Dec 2026, `CandidateRuntimePoolOwnerWrite`) | H1, H2 | Foreign CPIs / atoms cannot modify data or owner of Pool-owned accounts |
| `RuntimePoolNestedOutcome15` (via `NestedPoolGate`) | **Adopted** (9 Dec 2026) | H1, H2 (`NonPoolRootF16`) | Any nested Pool CPI in a non-Pool root aborts; forbids non-Pool roots from mutating Pool accounts via nested CPI |
| `AspisContracts.RUNTIME_CUSTODY21.preprocess13` | **Adopted** (main) | H1, H2 | Validator transaction preprocessing only mutates System-owned accounts |
| `FailedTransactionRow43` | **Adopted** (main) | H1, H2 (`TxClassF16.failed`) | Failed transactions roll back all non-System account data and all owners |
| `Poseidon2CRBound prob poolCompress Q_P poseidon2BirthdayBound collFound` | **Adopted (named computational assumption, 9 Dec 2026)** | H3 | Explicit query-bounded adversary (`Q_P` Poseidon2 compression queries) with explicit birthday term `Q_P^2 / (2 * (2^31 - 1)^8)` |
| `DataOwnerFaithfulLogs` / `DataOwnerFaithfulTerminal` | **Open named (NOT adopted)** | H1, H2 | Data-and-owner projection of unadopted `RuntimeFaithful31` / `FaithfulLogs6`. Strictly weaker than `RuntimeFaithful31` (which is **false on native SOL** and being repaired as `RuntimeFaithful32` in `gm-dsinv6`) because it omits the broken lamport equality while remaining sound on both SPL and native SOL. Automatically discharged by determinism on our concrete non-vacuity models. |
| `ForeignZeroAssignAtom` / `ForeignZeroAssignCpi` | **Open named (NOT adopted)** | H1, H2 | When a non-Pool instruction (`program_id ≠ pool`, e.g. System `assign`) changes an account's owner from `≠ pool` to `= pool`, the newly Pool-owned account's data bytes are all `0#u8` (Solana runtime invariant: only System-allocated zeroed accounts can be assigned to another program). |
| `WriteLogInBounds` | **Open named (NOT adopted)** | H1, H2 | Per-root write-bounds check `stop ≤ (st acc.key).copied_data.deref.val.length` at each `.WRITE` entry of a committed Pool trace log. |
| `PoolRootSourceF16` (inside `RootClassF16` / `TxClassF16`) | **Open named (NOT adopted)** | H1, H2 | Per-root Pool source-log correspondence classifying each committed Pool root into `initialize`, `deposit`, `checkpoint`, or `terminal` (analogous to unadopted `PoolRootSource4` / `CheckpointPoolSource58`). |
| `InitializeCreatedCopyFaithful` | **Open named (NOT adopted)** | H2 | Post-CPI pre-write state condition on the genesis `AS8I` `initialize` transaction: after `create_*_initialize_accounts_v1` CPIs finish, `accounts[0]` (master) has owner `pool` & length 384 and `accounts[1..8]` (lanes 0..7) have owner `pool` & length 768. |
| `TerminalAppendVerified` / `TerminalRootAppendSound` | **Open named (NOT adopted)** | H2 | Per-root bridge from the verified `AspisX1` / `verifier` return data (`result.verified_afterstate`) to the lane incremental-tree append relation (`next_pair_index = prev + 1`, canonical output pair leaf, updated `frontier` & `root`). Separates the Pool-side state invariant (M-F1-6) cleanly from the verifier statement soundness theorem (`E2EVerifierSoundness` / M-F1-2). |
| `PreInitNoCheckpoints` / `PreInitClean` | **Initial-state precondition** | H1 (`PreInitNoCheckpoints`), H2 (`PreInitClean`) | Before `initTx`, no Pool-owned `ASC8` checkpoints (and for H2, no Pool-owned `ASL8` lanes for `masterBytes`) exist. Discharged concretely on `emptyPreState system` in `E2EF16NonVacuityAudit`. |
| `RuntimeFaithful31` | **NOT USED (known false on native SOL)** | None | Deliberately excluded; coordinates with `gm-dsinv6` (`RuntimeFaithful32`) via `DataOwnerFaithfulLogs` / `DataOwnerFaithfulTerminal`. |
| `FaithfulLogs6`, `PoolRootSource4`, `CheckpointPoolSource58` | **NOT USED (not adopted)** | None | Replaced by the explicitly classified open hypotheses above. |

### Discharged Internal Bridges (Zero Extra Assumptions)
- **Symbolic Poseidon2 empty-root chain bridge** (`emptyNode_pool_eq_chain3`, `emptyNode_pool_eq_emptyAt3`, `pool_global_root_ok_eq_forestSuperRoot`): bridges `AspisPoolHashChainCertified3.checked_chain_nat3` and `POOL_V1_PAIR_EMPTY_ROOTS` to `MerkleForest.emptyNode` and `forestSuperRoot` with 0 kernel reduction of Poseidon2 rounds.
- **Strict and invariant lane-codec round-trip bridges** (`encode_lane_authenticated_decode_roundtrip`, `decode_lane_inv_on_laneBytes3`, `poolTreeStateInv_decode_lane_strict_eq`, `poolTreeStateInv_decode_lane_inv_eq`, `prepare_deposit_append_valid`): bridges both `decode_pool_v1_pair_forest_lane_state_v1` (`AS8D`) and `decode_lane_bytes_from_program_invariant_v1` (`AS8C`, `ASQ8`) directly to `laneBytes3` and `IncrTreeValid` for both empty (`next_leaf_index = 0`) and non-empty (`next_leaf_index > 0`) lanes.
- **Cross-Pool & cross-account isolation** (`hasMasterLaneHeader_of_decode_lane`, `hasMasterLaneHeader_of_decode_lane_inv`, `not_hasMasterLaneHeader_of_laneBytes3_ne`, `fresh_pda_not_pool_nonzero`, `deposit_page_safe_extract`, `prepare_terminal_marker_safe`): proves no write to another Pool, root page (`ASPR`), nullifier marker (`ASNM`), or checkpoint (`ASC8`) can overwrite `master` or any `laneKeys i` — with zero PDA collision axiom.

---

## 6. Exact Poseidon2 Collision Resistance Derivation (All Terms Shown)

Adopted owner decision (9 Dec 2026): Poseidon2 collision resistance is used **only** as the named computational assumption `Poseidon2CRBound prob poolCompress Q_P poseidon2BirthdayBound collFound` against a query-bounded adversary evaluating the 8-element M31 Poseidon2 compression function at most `Q_P` times.

- Base field modulus:
  $$p = 2^{31} - 1 = 2\,147\,483\,647$$
- Digest space cardinality (8 canonical M31 field elements per digest):
  $$N = (2^{31} - 1)^8 = 4\,523\,128\,468\,982\,697\,244\,226\,411\,796\,975\,436\,674\,509\,220\,810\,192\,511\,668\,431\,713\,828\,750\,334\,361\,61$$
- Exact birthday denominator vs. $2^{248}$:
  $$2N = 9\,046\,256\,937\,965\,394\,488\,452\,823\,593\,950\,873\,349\,018\,441\,620\,385\,023\,336\,863\,427\,657\,500\,668\,723\,22$$
  $$2^{248} = 4\,523\,128\,485\,832\,663\,883\,733\,241\,601\,901\,871\,400\,518\,358\,776\,001\,584\,532\,791\,311\,875\,309\,106\,626\,56$$
  Since $2N / 2^{248} \approx 1.999999992549 > 1$ (machine-checked in Lean as `poseidon2BirthdayBound_le_pow248`), for every $Q_P \in \mathbb{N}$:
  $$\mathrm{poseidon2BirthdayBound}(Q_P) = \frac{Q_P^2}{2(2^{31}-1)^8} \le \frac{Q_P^2}{2^{248}}.$$
- For any query budget $Q_P \le 2^{100}$ (machine-checked in Lean as `poseidon2BirthdayBound_le_linear_148`):
  $$\frac{Q_P^2}{2(2^{31}-1)^8} \le \frac{Q_P^2}{2^{248}} \le \frac{Q_P \cdot 2^{100}}{2^{248}} = \frac{Q_P}{2^{148}}.$$
- Concrete evaluated bounds (verified both in Python and in Lean via `p2cr_numeric_concrete_bounds` / `nonvacuity_headline3_p2cr_bound`, zero `native_decide`):

| Query Budget $Q_P$ | Exact $\frac{Q_P^2}{2(2^{31}-1)^8}$ | Power-of-2 $\frac{Q_P^2}{2^{248}}$ | Linearized $\frac{Q_P}{2^{148}}$ | Headroom below 100-bit D4 target |
| --- | --- | --- | --- | --- |
| $Q_P = 2^{80}$ | $1.615587 \times 10^{-27}$ ($\approx 2^{-89.000}$) | $2^{-88} \approx 3.231174 \times 10^{-27}$ | $2^{-68} \approx 3.388132 \times 10^{-21}$ | $+88$ bits (quadratic) / $+68$ bits (linear) |
| $Q_P = 2^{100}$ | $1.776357 \times 10^{-15}$ ($\approx 2^{-49.000}$) | $2^{-48} \approx 3.552714 \times 10^{-15}$ | $2^{-48} \approx 3.552714 \times 10^{-15}$ | **$+48$ bits** (since $Q_P = 2^{100}$ gives $2^{-48} \ll 1$) |

---

## 7. Compile Receipts & `#print axioms` Audit

All compiles ran on `BUILD_USER@BUILD_HOST` inside a fresh `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256` with `lean -M 7000`, `LEAN_PATH` = our output dir prepended to read-only `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (base merge commit `cac2b364885`, merging `origin/main` `f8885630f3c`).

### 7.1 Re-verified Existing `proofs/end-to-end/` Modules on `f8885630f3c`

(Updated to remove the 12 contract premises dropped in `2e674fa393c` / `f8885630f3c`.)

| Module | Exit | Wall Time | Peak RSS (KiB) | Swap | SHA-256 |
| --- | --- | --- | --- | --- | --- |
| `E2ERequestCodecBridge` | `0` | `4.90s` | `4,483,824` | `0` | `ecb7fd24d42b7c943e214177ea2c4d3e4aa85a5636ea4e1f331328f157c6a91e` |
| `E2EVerifierSoundness` | `0` | `4.06s` | `4,794,380` | `0` | `771d81ef9d6c1db633a00cb689ec1d3528f5d754af5c824e63a6dfbb4dcff4dc` |
| `E2ESplCustodyBridge` | `0` | `3.23s` | `5,006,184` | `0` | `9d3fe1bc6cde0595a3cb11ad2e8204a17bc67919fffd9ebc5bbd79810f65be15` |
| `E2ENativeDebitsJoin` | `0` | `2.72s` | `5,087,080` | `0` | `c125f4e66810b2d8308e4512ac990d5f14b8f4d2012a2130e3824c0fd038aaff` |
| `E2EAudit` | `0` | `2.60s` | `5,028,648` | `0` | `9d6cead80bc7517806459ab413988189c64d935dac07a95b30f003254b77e7a4` |

### 7.2 New M-F1-6 Modules (15,560 LOC total)

| Module | LOC | Exit | Wall Time | Peak RSS (KiB) | Swap | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- |
| `E2EMerkleForestModel` | 1,219 | `0` | `2.19s` | `1,956,988` | `0` | `f4c72fe3e6111b5856891991d88bd1138cb3a828d1c73a7a33c9bf78a7724ce9` |
| `E2EForestCarriedBorrow` | 1,959 | `0` | `6.97s` | `5,333,336` | `0` | `baaa5b65cb767ea66d9178a36462fb62468449556e6344388599d3d76070efc2` |
| `E2ECheckpointRootInvariant` | 3,653 | `0` | `19.43s` | `5,373,096` | `0` | `2d2a3504308a6ebe474c518b98582b73d7c3c30b78c161df2f9823028840eddf` |
| `E2ELeafTreeCore` | 2,883 | `0` | `10.54s` | `5,216,468` | `0` | `64a56d4d3aa44ac14ac2c422fd524077b261469df7cd96f22780da0e7f96f00b` |
| `E2ELeafProvenanceInvariant` | 5,019 | `0` | `17.24s` | `6,159,884` | `0` | `65e025fb0f2b3bdaba17a6c547c15bed4e92dc3c10b3d81a555be5e6798a5076` |
| `E2EF16NonVacuityAudit` | 827 | `0` | `3.02s` | `4,992,956` | `0` | `ccb7e289cc62fae2d19ab3f88eecfe22f5f4da94213edffc3ea74b99520661b0` |

### 7.3 `#print axioms` Audit Summary (from `E2EF16NonVacuityAudit`)

Verified by `grep -E "sorryAx|ofReduceBool|trustCompiler|native_decide"` on the full build-host `#print axioms` output: **ZERO matches** (`sorryAx`: 0, `Lean.ofReduceBool`: 0, `Lean.trustCompiler`: 0, new axioms: 0).

- **Pure Lean logic axioms only** (`[propext, Classical.choice, Quot.sound]`):
  - `AspisE2E.MerkleForest.forest_root_determines_leaves_or_collision`
  - `AspisE2E.MerkleForest.merkle_path_24_in_forest_or_collision`
  - `AspisE2E.MerkleForest.poseidon2BirthdayBound_le_pow248`
  - `AspisE2E.MerkleForest.poseidon2BirthdayBound_le_linear_148`
  - `AspisE2E.F16Audit.nonvacuity_merkle_forest_concrete_1leaf`
  - `AspisE2E.F16Audit.p2cr_numeric_concrete_bounds`
- **Standard Lean logic + frozen Aeneas opaque Solana SDK stubs from `AspisX2` only** (zero `sorryAx`, zero new axioms):
  - `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant`
  - `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant_from_initialize`
  - `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant`
  - `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant_with_p2cr`
  - `AspisE2E.F16Audit.concreteWritePost_poolWriteData`
  - `AspisE2E.F16Audit.concreteWritePost_poolFrame12`
  - `AspisE2E.F16Audit.id_ownerRow`
  - `AspisE2E.F16Audit.id_zeroAssign`
  - `AspisE2E.F16Audit.id_verifierFrame`
  - `AspisE2E.F16Audit.carried_borrow_f16_changing_state_consistent`
  - `AspisE2E.F16Audit.nonvacuity_headline1_checkpoint_roots`
  - `AspisE2E.F16Audit.nonvacuity_headline2_checkpoint_tree_leaves`
  - `AspisE2E.F16Audit.nonvacuity_headline3_p2cr_bound`
  - `AspisE2E.F16Audit.nonvacuity_headline3_positive_mass`

*(Every non-logic symbol in the `#print axioms` lists is strictly an existing frozen Aeneas opaque external declaration in `AspisX2`: `solana_pubkey.Pubkey`, `solana_hash.Hash`, `solana_rent.Rent`, `solana_sha256_hasher.hashv`, `account_write.*`, `processor.runtime_stack_height_v1`, `solana_instruction.*`, `solana_sdk_ids.*`, `solana_account_info.*`, `solana_program.program.*`, `solana_system_interface.instruction.*`, `solana_clock.Clock.*`, `alloc.rc.Rc`, `core.cell.Ref`, `core.cell.RefCell`, `BoxArray.*`, `alloc.vec.Vec.into_boxed_slice`, `core.slice.*`, `core.str.*`.)*


---

## Second pass (gm-e2ef16b)

**Verdict**: `APPEND=RETIED` · `NONVACUOUS=RELATIVE` · `SOURCE=DISCHARGED` · `SORRY=0` · `NEW_AXIOMS=0` · `NATIVE_DECIDE=0`

Addresses all four Lead Review findings on `74b4034bc77` without renaming around any symbol.

### 8.1 Finding 1 (`APPEND=RETIED`): `TerminalRootAppendSound` Retied to Each Root's Own Forward Run

Why retied rather than proved unconditionally from `AspisX2` alone: `AspisX2` (the Pool program) does not recompute the 20 Poseidon2 append parents on-chain during a terminal spend; `afterstate.next_root = appendPathPrefix ...` and the carry-frontier equations come from ZK soundness of `AspisX1` (`Rspend` on a `¬ rustFails` world under concrete verifier invocation), whereas Headline 2 is a deterministic invariant parameterized by generic `invoke : InvocationSemantics`. In pass 1 (`E2ELeafTreeCore.lean:2414`), `TerminalRootAppendSound` quantified over EVERY `accounts`, `data`, and `layout` without referencing `r : Execution21` or tying `layout` to `plan_pair_forest_spend_layout_v1` of the actual run (the exact anti-pattern from `AspisNativePhysicalSeq.lean:131`).

#### Before (`74b4034bc77`, `proofs/end-to-end/E2ELeafTreeCore.lean:2414-2429`)

```lean
def TerminalRootAppendSound
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) : Prop :=
  ∀ (accounts : Slice solana_account_info.AccountInfo) (data : Slice U8)
    (slot : U64) (rent : solana_rent.Rent) (r0 r1 : Unit) (log : List (Entry Unit)),
    run solana pool accounts data slot rent r0 [] = .ok ((.Ok (), r1), log) →
    ∀ (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (verified : pair_forest.TerminalVerifiedV1)
      (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1)
      (l1 l2 : List (Entry Unit)) (host1 : Unit),
      pair_forest.load_terminal_inputs_v1 pool accounts data = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      verifyTrace pool accounts inputs layout slot () l1 = .ok ((.Ok verified, host1), l2) →
      pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated = .ok result →
      TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate
```

#### After (`proofs/end-to-end/E2ELeafTreeCore.lean:2424-2447`)

```lean
def TerminalRootAppendSound
    (pool : solana_pubkey.Pubkey) (masterBytes : Array U8 32#usize)
    (r : Execution21) : Prop :=
  match r with
  | .call ix infos _ _ _ _ _ =>
    ix.program_id = pool →
    ∀ (clock : solana_clock.Clock) (rent : solana_rent.Rent)
      (inputs : pair_forest.TerminalInputsV1)
      (layout : pair_forest.PairForestSpendLayoutV1)
      (marker : nullifier.PlannedPairForestNullifierMarkerV1)
      (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
      (created : Option Usize) (rt1 : Unit) (l1 : List (Entry Unit))
      (verified : pair_forest.TerminalVerifiedV1) (host1 : Unit) (l2 : List (Entry Unit))
      (result : aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalResultV1),
      solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock) →
      solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
      pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) →
      terminalPoolBytes inputs.request = masterBytes →
      prepareTrace solana pool infos inputs rent () [] =
        .ok ((.Ok (layout, marker, plan, feePlan, created), rt1), l1) →
      verifyTrace pool infos inputs layout clock.slot () l1 =
        .ok ((.Ok verified, host1), l2) →
      pair_forest_dispatch.AuthenticatedPairForestResultV1.impl.value verified.authenticated =
        .ok result →
      TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate
  | _ => True
```

Every single variable is now uniquely determined by `r`'s own forward run:
- `ix`, `infos`: fixed by `r = .call ix infos ...` (`ix.program_id = pool`).
- `clock`, `rent`: uniquely pinned by `Clock::get` and `Rent::get`.
- `inputs`: uniquely pinned by `load_terminal_inputs_v1 pool infos ix.data.slice`.
- `layout`, `marker`, `plan`, `feePlan`, `created`, `rt1`, `l1`: uniquely pinned by `prepareTrace solana pool infos inputs rent () []` (which executes `plan_pair_forest_spend_layout_v1` inside `prepare_terminal_v1`).
- `verified`, `host1`, `l2`: uniquely pinned by `verifyTrace pool infos inputs layout clock.slot () l1`.
- `result`: uniquely pinned by `AuthenticatedPairForestResultV1::value verified.authenticated`.

#### Satisfiability & Automatic Non-Terminal Discharge (Proved in `E2ELeafTreeCore.lean` & `E2EF16NonVacuityAudit.lean`)
- `terminalRootAppendSound_of_nonPool`: holds trivially for any non-Pool root (`ix.program_id ≠ pool`).
- `terminalRootAppendSound_of_initialize`, `terminalRootAppendSound_of_deposit`, `terminalRootAppendSound_of_checkpoint`: hold unconditionally (zero SDK rows!) for all three non-terminal Pool handlers via `initialize_load_terminal_ne`, `deposit_load_terminal_ne`, `checkpoint_load_terminal_ne` (in `E2EPoolDispatch32.lean`).
- `terminalRootAppendSound_of_forward_run`: reduces `TerminalRootAppendSound` for a real terminal call root to the single forward-run `TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate`.
- `terminalAppendVerified_satisfiable_concrete`: **unconditionally** (pure Lean logic `[propext, Classical.choice, Quot.sound]`, zero SDK axioms!) constructs a concrete `afterstate : PoolV1PairVerifiedAfterstateV1` satisfying `TerminalAppendVerified lane req afterstate` for any valid lane (`next_leaf_index < 2^20`) and any request (`PrivateTransfer` or `Withdrawal`) with canonical output pair leaf.
- `nonvacuity_terminal_append_sound_real_call`: packages both `terminalRootAppendSound_of_forward_run` and `terminalAppendVerified_satisfiable_concrete` on a real terminal call root.

---

### 8.2 Finding 3 (`SOURCE=DISCHARGED`): `PoolRootSourceF16` Discharged via `process_instruction_dispatch_faithful`

Ported the minimum needed from `archive codex/ds-inv-20261208` (`0343e1a8613`, `PoolDispatchAndInit6.lean`, `PoolCombinedNative32.lean`, `PoolNativeLamportBounds32.lean`) adapted to `f8885630f3c` in new module `proofs/end-to-end/E2EPoolDispatch32.lean` (2,994 LOC):
- `AspisRefine.Pool.Combined32` & `AspisRefine.Pool.Faithful32`: 32-bit trace model (`Entry32`, `processTrace32`, `dispatchTrace32`, `run32`, `RuntimeFaithful32`, `RuntimeFaithfulPool32`, `pool_satisfier32`).
- `AspisE2E.PoolDispatch32.process_instruction_dispatch_faithful`: from `processor.process_instruction program accounts data = .ok (.Ok ())` and `RuntimeFaithfulPool32`, proves that exactly one of the four real handlers (`initialize`, `checkpoint`, `deposit`, `terminal`) ran and derives its per-handler faithfulness.
- `AspisE2E.PoolDispatch32.run32_to_run30_data_owner`: lifts a 32-bit terminal execution (`run32`, `RuntimeFaithful32`, `WriteLogInBounds32`, adopted lamport/create/frame rows) into `Combined30.run`, `WriteLogInBounds`, and `DataOwnerFaithfulTerminal` uniformly for BOTH SPL and Native SOL.
- `AspisE2E.CheckpointRoots.poolRootSourceF16_of_entrypoint` & `initialize_of_entrypoint_magic`: completely discharge `PoolRootSourceF16`, `DataOwnerFaithfulLogs`, and `DataOwnerFaithfulTerminal` from all top-level headlines!

#### Before (`74b4034bc77`, `proofs/end-to-end/E2ECheckpointRootInvariant.lean:528-564`)

```lean
inductive RootClassF16
    (pool : solana_pubkey.Pubkey) (cellBytes : PoolCellBytes)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState) : Execution21 → Prop where
  | poolRoot (root : Execution21)
      (hSucc : root.RootSuccess)
      (hSrc : PoolRootSourceF16 pool cellBytes u s v w root) : ...
  | nonPoolRoot ...
```
(Headline 1b's `hInitRoot` and Headline 2's `initRoot` also assumed `initializeTrace` + `DataOwnerFaithfulLogs` directly.)

#### After (`proofs/end-to-end/E2ECheckpointRootInvariant.lean:457-776`)

```lean
inductive PoolRootEntrypointF16
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey)
      (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool32 pool infos ix.data.slice u s v w lamportPost root)
      (hBounds : ∀ log, processTrace32 pool infos ix.data.slice [] = .ok (.Ok (), log) →
        WriteLogInBounds32 u s v w lamportPost root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (hEntryLamports : AspisContracts.EntryLamports cellLamports infos root) :
      PoolRootEntrypointF16 pool cellBytes cellLamports u s v w lamportPost root

inductive RootClassF16 ... : Execution21 → Prop where
  | poolRoot (root : Execution21) (hSucc : root.RootSuccess)
      (hEp : PoolRootEntrypointF16 pool cellBytes cellLamports u s v w lamportPost root) : ...
  | nonPoolRoot ...
```
- **Headline 1a (`checkpoint_root_sequence_invariant`)**: `hClass` now uses `TxClassF16` with `PoolRootEntrypointF16` + adopted lamport/create/frame rows (`createBoundary`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`, `unsignedFrame`, `signedFrame`, `createFrame`, `lamportBoundary`, `lamportsCarried`). Zero `PoolRootSourceF16`, zero `DataOwnerFaithfulLogs`, zero `DataOwnerFaithfulTerminal`.
- **Headline 1b (`checkpoint_root_sequence_invariant_from_initialize`)**: `hInitRoot` now takes `r.RootSuccess ∧ PoolRootEntrypointF16 ... r` (zero `initializeTrace` / `DataOwnerFaithfulLogs`).
- **Headline 2 (`checkpoint_tree_sequence_invariant`)**: `initRoot` now takes `processor.process_instruction`, `RuntimeFaithfulPool32`, `WriteLogInBounds32`, `hInitMagic : initIx.data.slice.val.take 4 = [65#u8, 83#u8, 56#u8, 73#u8]` (discharged via `initialize_of_entrypoint_magic`), `hInitCopy` (tied to `initInfos` and `initIx.data.slice`), and `hInitMasterKey`; `initTail` and `rest` use `RootClassF16` / `TxClassF16` (`PoolRootEntrypointF16`) + retied `TerminalRootAppendSound`.
- **Headline 3 (`checkpoint_tree_sequence_invariant_with_p2cr`)**: unchanged (already clean).

---

### 8.3 Finding 2 (`NONVACUOUS=RELATIVE`): Honest Witness Inventory & Pass-1 `hInitCopy` Bug Fix

#### Pass-1 Bug Caught and Fixed
In pass 1 (`E2EF16NonVacuityAudit.lean:541-542`), `nonvacuity_headline2_checkpoint_tree_leaves` chose `s0 := emptyPreState system` (every account owned by `system`, len `0`) together with identity CPIs `idInvokePost`/`idSignedPost`, so `sMid := fold ... s0 cpiLog = s0`, making `(sMid a0.key).copied_owner = system ≠ pool` and `len = 0 ≠ 384`. Thus pass 1's assumed hypothesis `hInitCopy : InitializeCreatedCopyFaithful ... (emptyPreState system)` was **unsatisfiable** on that witness.

**Fix**: Replaced `emptyPreState system` with `preAllocZeroState pool system master laneKeys` (pre-allocated zeroed Pool accounts: `master` owned by `pool` with 384 `0#u8` bytes, `laneKeys 0..7` owned by `pool` with 768 `0#u8` bytes, all other keys `system`-owned `[]`) and **PROVED**:
- `preAllocZeroState_preInitNoCheckpoints` (byte 2 = `0 ≠ 67`),
- `preAllocZeroState_preInitClean` (len `384 ≠ 768` at master; byte 2 = `0 ≠ 76` at lanes),
- **`preAllocZeroState_initCopyFaithful`** (`InitializeCreatedCopyFaithful` is now **PROVED**, not assumed!).

Also fixed `mkRootCall` to carry the real `dataVec : alloc.vec.Vec U8` (not `[]`) so `ix.data.slice = dataVec.slice`.

#### Why `NONVACUOUS=RELATIVE` (Not `FULL`)
`AspisX2/FunsExternal.lean` declares Solana SDK types and calls (`Pubkey`, `AccountInfo`, `try_borrow_data`, `Clock::get`, `Rent::get`, `write_account_data_v1`, `invoke_for_return_data_v1`, `invoke_signed_copy_v1`, etc.) as opaque frozen `axiom`s. No Lean term can reduce `processor.process_instruction` on a concrete `AccountInfo` without assuming the opaque SDK/execution hypotheses listed below. Therefore the sequence witnesses for Headlines 1a, 1b, and 2 are honestly classified **`NONVACUOUS=RELATIVE`** (while Headline 3, `nonvacuity_merkle_forest_concrete_1leaf`, and `terminalAppendVerified_satisfiable_concrete` are **unconditional**).

#### Witness Premise Ledger (`E2EF16NonVacuityAudit.lean`)

Witnesses provided:
- **Single-tx `ts = [tx]`** (`nonvacuity_headline1a_single_tx`, Headline 1a, 2 threaded roots `[ckRoot, termRoot]`, extracts `prov.txIdx = 0 ∧ prov.rootIdx = 0 < 1`),
- **3-tx `[initTx, ckTx, termTx]`** (`nonvacuity_headline1_checkpoint_roots`, Headline 1b),
- **4-tx `[initTx, depTx, ckTx, termTx]`** (`nonvacuity_headline2_checkpoint_tree_leaves`, Headline 2, covering all 4 Pool handlers),
- **Finding 1 real-call witness** (`nonvacuity_terminal_append_sound_real_call`),
- **Changing-state consistency** (`carried_borrow_f16_changing_state_consistent`),
- **Unconditional witnesses**: `nonvacuity_merkle_forest_concrete_1leaf`, `p2cr_numeric_concrete_bounds`, `nonvacuity_headline3_p2cr_bound`, `nonvacuity_headline3_positive_mass`.

| Premise / Component | Status in Second-Pass Witnesses | Exact Discharge / Reason Assumed |
| --- | --- | --- |
| `concreteWritePost_poolWriteData`, `concreteWritePost_poolFrame12` | **PROVED** (unconditional) | Concrete byte-slice patcher `concreteWritePost` |
| `concrete_createBoundary`, `concrete_verifierBoundary` | **PROVED** (unconditional) | Exact identity wrappers on `invoke_signed_copy_v1` / `invoke_for_return_data_v1` |
| `id_ownerRow`, `id_zeroAssign`, `id_unsignedFrame`, `id_signedFrame`, `id_createFrame`, `id_verifierFrame` | **PROVED** (unconditional) | Concrete `idInvokePost` / `idSignedPost` |
| `transferLamportsPoolFnV2_satisfier` | **PROVED** (unconditional) | Concrete `AspisContracts.concreteTransferLamportsPost` |
| `PreInitNoCheckpoints`, `PreInitClean` | **PROVED** (from `pool ≠ system`) | `preAllocZeroState_preInitNoCheckpoints`, `preAllocZeroState_preInitClean` |
| **`InitializeCreatedCopyFaithful`** (H2) | **PROVED** (no longer assumed!) | `preAllocZeroState_initCopyFaithful` (requires `initInfos[0].key = master`, `initInfos[1+i].key = laneKeys i`, `laneKeys i ≠ master`) |
| `RuntimeFaithfulPool32` (every Pool root) | **PROVED** | `pool_satisfier32` from `processTrace32` determinism |
| `PoolRootSourceF16`, `DataOwnerFaithfulLogs`, `DataOwnerFaithfulTerminal` | **DISCHARGED** | `poolRootSourceF16_of_entrypoint` + `initialize_of_entrypoint_magic` |
| `Transactions13`, `Thread21`, `preprocess13`, `RootClassF16`, `TxClassF16` | **PROVED** | Concrete `mkCommittedTxRoots` / `mkCommittedTx` / `mkRootCall` / `mkPoolRootEntrypoint` |
| `TerminalRootAppendSound` for `depTx` and `ckTx` (H2) | **PROVED** | `terminalRootAppendSound_of_deposit`, `terminalRootAppendSound_of_checkpoint` |
| `TerminalRootAppendSound` for `termTx` (H2) | **REDUCED** to 1 forward-run `TerminalAppendVerified` | `terminalRootAppendSound_of_forward_run` (eliminates pass 1's `∀ r, TerminalRootAppendSound ... r`) |
| `TerminalAppendVerified` satisfiability | **PROVED** (unconditional) | `terminalAppendVerified_satisfiable_concrete` (pure Lean logic) |
| Headline 3 (`Poseidon2CRBound`, birthday bounds, positive mass) | **PROVED** (unconditional / relative to collision for positive mass) | `nonvacuity_headline3_p2cr_bound`, `p2cr_numeric_concrete_bounds`, `nonvacuity_headline3_positive_mass` |
| Adopted SDK contracts (`eqRow`, `bytesRow`, `clone`, `metas`, `*Meta`, `boxFromVec`, `carried`, `lamportsCarried`, `builders`, `systemId`, `tokenId`, `hMasterBytes`, `hPoolNeSys`, `hPoolNeTok`) | **ASSUMED** (relative witness hypotheses) | Opaque frozen Aeneas SDK axioms in `AspisX2/FunsExternal.lean` |
| Per-root `processor.process_instruction ... = .ok (.Ok ())` & `processTrace32 ... = .ok (.Ok (), log32)` (+ `hDepHandler`, `hCkHandler`, `hTermRun30`, `hTermClock`, `hTermRent`, `hTermLoad`, `hTermTgt`, `hTermPrep`, `hTermVer`, `hTermAuth`, `hInitMagic`) | **ASSUMED** (relative witness hypotheses) | `process_instruction` calls opaque frozen SDK axioms (`Clock::get`, `Rent::get`, `try_borrow_data`, `write_account_data_v1`, `invoke_for_return_data_v1`) |
| Per-root `WriteLogInBounds32`, `EntryOwner8`, `EntryData`, `EntryLamports` | **ASSUMED** (relative witness hypotheses) | Depends on concrete `log32` and opaque `AccountInfo` cell handles |
| Single forward-run `hTermAppendSingle : TerminalAppendVerified termInputs.lane termInputs.request termResult.verified_afterstate` (H2) | **ASSUMED** (relative witness hypothesis; separately proved satisfiable by `terminalAppendVerified_satisfiable_concrete`) | ZK verifier soundness (`AspisX1` / `E2EVerifierSoundness`) |

---

### 8.4 Finding 4: All-Records Quantifier Audit Over Every Premise of All Three Headlines

Every `∀` over a record type (`Instruction`, `AccountInfo`, `Slice AccountInfo`, `Slice U8`, `PairForestSpendLayoutV1`, `TerminalInputsV1`, `TerminalWithdrawalPlanV1`, `PlannedPairForestNullifierMarkerV1`, `TerminalVerifiedV1`, `PoolV1PairForestTerminalResultV1`, `Clock`, `Rent`, `PhysicalAccountState`, `ObservedTransaction13`, `Execution21`, `AccountMeta`, `Vec`, `Array`, `Pubkey`, `U64`, etc.) appearing in ANY premise of Headlines 1a, 1b, 2, and 3 is audited below:

| Premise (Headlines) | Record-Quantified Variables | What Ties Each Variable to the Forward Run / Why Satisfiable | Audit Verdict |
| --- | --- | --- | --- |
| `hPoolNeSys` (H1a, H1b, H2) | `∀ sys : Pubkey` | Tied by `solana_sdk_ids.system_program.id = .ok sys` (singleton deterministic constant `system`). | **OK** |
| `eqRow : poolPubkeyEq`, `bytesRow : poolPubkeyBytes` (H1a, H1b, H2) | `∀ x y : Pubkey`, `∀ b : Array U8 32` | Pure value-level Solana SDK type-model equations on `Pubkey::eq`/`to_bytes`/`new_from_array` (adopted). | **OK** |
| `clone : poolAccountInfoClone` (H1a, H1b, H2) | `∀ a : AccountInfo` | Pure SDK `Clone` contract on a single `AccountInfo` (adopted). | **OK** |
| `metas`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`, `builders` (H1a, H1b, H2) | `∀` pubkeys / seeds / lamports / space / writable flag | Pure SDK instruction-builder contracts describing `AccountMeta::new*` and `system_instruction::*` (adopted). | **OK** |
| `createBoundary : invokeSignedCopyOne`, `verifierBoundary : invokeForReturnData` (H1a, H1b, H2) | `∀ ix infos seeds idx` | Pure functional extensionality equations (`account_write.invoke_* = execute/invoke`); trivially satisfied by `rfl` (`concrete_createBoundary`, `concrete_verifierBoundary`). | **OK** |
| `boxFromVec : BoxArrayFromVec8 Lane12` (H1a, H1b, H2) | `∀ v s arr` | Pure Rust stdlib `Vec::into_boxed_slice` + `Box<[T; 8]>::try_from` length/element preservation. | **OK** |
| `carried : PoolBorrowCarried cellBytes` (H1a, H1b, H2) | `∀ a guard release bytes` | Per-cell carried borrow (`try_borrow_data` + `deref` → `cellBytes a.data`); **NO `PhysicalAccountState` quantifier** (verified consistent across state mutation by `carried_borrow_f16_changing_state_consistent`). | **OK** |
| `lamportsCarried : PoolLamportsCarried cellLamports` (H1a, H1b, H2) | `∀ a lam` | Per-cell carried lamports (`AccountInfo::lamports` → `cellLamports a.lamports`); **NO `PhysicalAccountState` quantifier**. | **OK** |
| `ownerRow : PoolCpiOwnerWriteRow`, `zeroAssign : ForeignZeroAssignCpi` (H1a, H1b, H2) | `∀ ix infos seeds before key` | Runtime transition-function contracts on `(u, s, v)` guarded by `ix.program_id ≠ pool` and `(before key).copied_owner` (concretely satisfied by `id_ownerRow`, `id_zeroAssign`). | **OK** |
| `unsignedFrame`, `signedFrame`, `createFrame`, `verifierFrame` (H1a, H1b, H2) | `∀ ix infos seeds before key` | Runtime non-writable frame contracts on `(u, s, v)` guarded by `¬ instructionWritable ix key` (concretely satisfied by `id_*Frame`). | **OK** |
| `writeData : poolWriteData`, `writeFrame : poolFrame12` (H1a, H1b, H2) | `∀ acc start stop bytes before key` | Exact byte-range patch and non-target frame semantics of `w : WriteDataPostState` (concretely satisfied by `concreteWritePost_poolWriteData`, `concreteWritePost_poolFrame12`). | **OK** |
| `lamportBoundary : transferLamportsPoolFnV2` (H1a, H1b, H2) | `∀ fromAcc toAcc amount before` | Exact debit/credit/frame semantics of `lamportPost` guarded by `fromAcc.key ≠ toAcc.key`, no underflow/overflow, `transfer_lamports_v1 = .ok (.Ok ())` (concretely satisfied by `transferLamportsPoolFnV2_satisfier`). | **OK** |
| `PreInitNoCheckpoints` / `PreInitClean` (H1a, H1b, H2) | `∀ k ck` | Tied to the single concrete initial state `before` (proved on `preAllocZeroState`). | **OK** |
| `hClass : ∀ t ∈ ts, TxClassF16 ... t` (H1a, H1b, H2) | `∀ t ∈ ts`, `∀ r ∈ t.instructions` | Tied to the concrete list `ts` and each transaction's concrete `t.1.instructions`; `preprocess13` and `FailedTransactionRow43` are tied to `t.1`. | **OK** |
| `PoolRootEntrypointF16` inside `RootClassF16` (H1a, H1b, H2) | `hFaith : ∀ log, processTrace32 pool infos ix.data.slice [] = .ok (.Ok (), log) → ...`; `hBounds : ∀ log, ...`; `EntryOwner8` / `EntryData` / `EntryLamports : ∀ i a` | `ix`, `infos`, `ix.data.slice`, `root.pre`, `root.post` are all fixed to `root = .call ix infos ...`; `log` is uniquely determined by deterministic `processTrace32`; `(i, a)` is tied by `Slice.index_usize infos i = .ok a` on `root`'s own `infos` (proved by `mkPoolRootEntrypoint`). | **OK** |
| `nonPoolRoot` inside `RootClassF16` (H1a, H1b, H2) | `AtomPoolOwnerWrite`, `ForeignZeroAssignAtom`, `NestedPoolGate` | Tied by structural recursion to the concrete `body` tree of `.call ix infos ...` with `ix.program_id ≠ pool`. | **OK** |
| `hInitCopy` (H2) + `InitializeCreatedCopyFaithful` | `∀ rent log`, `∀ cpiLog writeLog`, `∀ a0`, `∀ i ai` | Tied to `initRoot = .call initIx initInfos ...`, `initRoot.pre`, and deterministic `initializeTrace solana pool initInfos initIx.data.slice rent () []`; `cpiLog ++ writeLog = log` splits pure `.pool` prefix from pure `.WRITE` suffix; `a0`/`ai` tied to `initInfos[0]`/`initInfos[1+i]`. **Proved** on `preAllocZeroState` (`preAllocZeroState_initCopyFaithful`), fixing pass 1's contradiction. | **OK (FIXED)** |
| **`TerminalRootAppendSound`** (H2) | `∀ clock rent inputs layout marker plan feePlan created rt1 l1 verified host1 l2 result` | **FIXED IN PASS 2**: `ix`, `infos` fixed by `r = .call ix infos ...`; `clock`/`rent` pinned by `Clock::get`/`Rent::get`; `inputs` pinned by `load_terminal_inputs_v1 pool infos ix.data.slice`; `layout` (plus `marker, plan, feePlan, created, rt1, l1`) pinned by `prepareTrace` (executing `plan_pair_forest_spend_layout_v1`); `verified` pinned by `verifyTrace`; `result` pinned by `AuthenticatedPairForestResultV1::value`. Zero free `accounts`/`data`/`layout` quantifiers! Satisfiability proved by `terminalRootAppendSound_of_forward_run` + `terminalAppendVerified_satisfiable_concrete`. | **OK (FIXED)** |
| `hCR : Poseidon2CRBound`, `hBadImpliesColl` (H3) | `∀ A B`, `∀ ω : Ω` | Standard probability-space monotonicity & event-inclusion over the chosen `Ω` (unconditionally satisfied by `nonvacuity_headline3_p2cr_bound` and `nonvacuity_headline3_positive_mass`). | **OK** |

*(Note: The universal quantifiers over `(i, j, accounts, data, slot, rent, r0, r1, log, inputs)` and `(altLeaves, note, path)` at the end of Headlines 1a, 1b, and 2 are in the **conclusions** — proved postconditions, not assumed premises — and are instantiated directly by each terminal root's own `(infos, ix.data.slice, clock.slot, rent, inputs)`.)*

---

### 8.5 Second-Pass Compile Receipts & `#print axioms` Audit

All compiles ran on `BUILD_USER@BUILD_HOST` under `OFFLOADS/codex-e2e-f16b-20261209`, each in its own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256` scope with `lean -M 7000`, against read-only `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (base commit `74b4034bc77`, merged with `origin/main` `f8885630f3c`). Host free disk remained `> 60 GiB` for every completed compile (`61–65 GiB` available).

| Module | LOC | Exit | Wall Time | Peak RSS (KiB) | Swap | SHA-256 |
| --- | --- | --- | --- | --- | --- | --- |
| `E2EMerkleForestModel` (unchanged) | 1,219 | `0` | `3.79s` | `1,988,940` | `0` | `f4c72fe3e6111b5856891991d88bd1138cb3a828d1c73a7a33c9bf78a7724ce9` |
| `E2EForestCarriedBorrow` (unchanged) | 1,959 | `0` | `14.24s` | `5,388,964` | `0` | `baaa5b65cb767ea66d9178a36462fb62468449556e6344388599d3d76070efc2` |
| `E2EPoolDispatch32` (**new**) | 2,994 | `0` | `10.53s` | `5,297,076` | `0` | `d229a5d4f2d055c9387f36540cc59b9c1ce36e4a3a3354cbd9a17bf1ac108a5f` |
| `E2ECheckpointRootInvariant` (updated) | 3,960 | `0` | `16.58s` | `5,501,528` | `0` | `e3bb3c8cae66f54b81f4748dfefe5b0c9668bc5d6655b0d59d2d0257e732a647` |
| `E2ELeafTreeCore` (updated) | 3,041 | `0` | `15.34s` | `5,332,744` | `0` | `a76e59011e48c1fe2b009035bab0a5b6771cb87afbcecb91204d5c0492cbd8fd` |
| `E2ELeafProvenanceInvariant` (updated) | 5,080 | `0` | `29.25s` | `6,275,156` | `0` | `d18fbc89ce9f82c7d78b8effabfff9361fadc9c140116b3acb10c66521ead393` |
| `E2EF16NonVacuityAudit` (updated) | 1,233 | `0` | `5.15s` | `5,038,268` | `0` | `ccf5d1e0fc71e7b45c4e6b222338bff9eeb4e6737ec575ea75fa4eac81ce9234` |

#### Second-Pass `#print axioms` Verification (`E2EF16NonVacuityAudit`)

Verified via `grep -E "sorryAx|ofReduceBool|trustCompiler|native_decide"` on `OFFLOADS/codex-e2e-f16b-20261209/E2EF16NonVacuityAudit.log`: **`FORBIDDEN_AXIOMS=0`** (`sorryAx`: 0, `Lean.ofReduceBool`: 0, `Lean.trustCompiler`: 0, new axioms: 0).

- **Pure Lean logic axioms only** (`[propext, Classical.choice, Quot.sound]`):
  - `AspisE2E.LeafTreeCore.terminalAppendVerified_satisfiable_concrete`
  - `AspisE2E.F16Audit.nonvacuity_merkle_forest_concrete_1leaf`
  - `AspisE2E.F16Audit.p2cr_numeric_concrete_bounds`
- **Standard Lean logic + frozen Aeneas opaque Solana SDK stubs from `AspisX2` only** (zero `sorryAx`, zero new axioms):
  - `AspisE2E.PoolDispatch32.process_instruction_dispatch_faithful`
  - `AspisE2E.PoolDispatch32.run32_to_run30_data_owner`
  - `AspisE2E.CheckpointRoots.poolRootSourceF16_of_entrypoint`
  - `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant`
  - `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant_from_initialize`
  - `AspisE2E.LeafTreeCore.terminalRootAppendSound_of_forward_run`
  - `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant`
  - `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant_with_p2cr`
  - `AspisE2E.F16Audit.preAllocZeroState_preInitClean`
  - `AspisE2E.F16Audit.preAllocZeroState_initCopyFaithful`
  - `AspisE2E.F16Audit.nonvacuity_terminal_append_sound_real_call`
  - `AspisE2E.F16Audit.carried_borrow_f16_changing_state_consistent`
  - `AspisE2E.F16Audit.nonvacuity_headline1a_single_tx`
  - `AspisE2E.F16Audit.nonvacuity_headline1_checkpoint_roots`
  - `AspisE2E.F16Audit.nonvacuity_headline2_checkpoint_tree_leaves`
  - `AspisE2E.F16Audit.nonvacuity_headline3_p2cr_bound`
  - `AspisE2E.F16Audit.nonvacuity_headline3_positive_mass`


---

## Third pass (gm-e2ef16c)

**Verdict**: `POOL33=RESTATED` · `NONVACUOUS=RELATIVE` · `APPENDPLAN=WRITTEN` · `SORRY=0` · `NEW_AXIOMS=0` · `NATIVE_DECIDE=0`

Closes Open Item 2 of `docs/end-to-end/REVIEW-gm-e2ef16b.md` (restating all three headlines, `PoolRootEntrypointF16`, `NestedPoolGate`, `TerminalRootAppendSound`, and all non-vacuity witnesses through ADOPTED per-invocation `AspisContracts.RuntimeFaithfulPool33` and `InvocationSyscalls7` with zero 0-argument stack-height / `Clock.get` / `Rent.get` premises) and delivers the Open Item 1 scoping plan in [`docs/end-to-end/TERMINAL-APPEND-PLAN.md`](TERMINAL-APPEND-PLAN.md).

### 9.1 Ported `PoolInvocationEnv7` Closure (9 Dec 2026 Pin)

Ported the exact minimal 4-file closure of `PoolInvocationEnv7.lean` (`archive codex/ds-inv-20261208 7f7ddd1594d`, using the 9-Dec-pin rebased copy from `archive wip/e2e-exh 019174f4bbc` whose theorem statements are identical):
- `proofs/sequence-invariants/PoolCombinedNative32.lean`
- `proofs/sequence-invariants/PoolNativeLamportBounds32.lean`
- `proofs/sequence-invariants/PoolDispatchAndInit6.lean`
- `proofs/sequence-invariants/PoolInvocationEnv7.lean` (defines `InvocationSyscalls7`, `processAt7`, `processTraceAt7`, ADOPTED `AspisContracts.RuntimeFaithfulPool33` at `:457`, ADOPTED `AspisContracts.RuntimePoolNestedOutcome15At7` at `:476`, `pool_satisfier33`, `nested_outcome_violator7`, and the Condition 1 Ok lemma `processTraceAt7_logged_writes_and_transfers_ok` at `:2027`).

Refactored `proofs/end-to-end/E2EPoolDispatch32.lean` (2,994 → 1,623 LOC) to import `PoolInvocationEnv7` and `PoolNativeLamportBounds32` directly and prove `AspisE2E.PoolDispatch32.processAt7_dispatch_faithful_f16` using `processAt7 env`, ADOPTED `AspisContracts.RuntimeFaithfulPool33 env`, `processTraceAt7_cases`, and `processTraceAt7_logged_writes_and_transfers_ok`.

---

### 9.2 Before / After Statements (`RuntimeFaithfulPool32` → `RuntimeFaithfulPool33`, Zero 0-Arg Syscall Premises)

#### A. `PoolRootEntrypointF16` (`proofs/end-to-end/E2ECheckpointRootInvariant.lean`)

**Before (Pass 2, `fe0d706e313`, lines 465–487):**
```lean
inductive PoolRootEntrypointF16
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool32 pool infos ix.data.slice u s v w lamportPost root)
      (hBounds : ∀ log, processTrace32 pool infos ix.data.slice [] = .ok (.Ok (), log) →
        WriteLogInBounds32 u s v w lamportPost root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (hEntryLamports : AspisContracts.EntryLamports cellLamports infos root) : ...
```

**After (Pass 3, `E2ECheckpointRootInvariant.lean:471–496`):**
```lean
inductive PoolRootEntrypointF16
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes) (cellLamports : PoolCellLamports)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (root : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : root = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool33 env pool infos ix.data.slice u s v w lamportPost root)
      (hBounds : ∀ log, processTraceAt7 env pool infos ix.data.slice [] = .ok (.Ok (), log) →
        WriteLogInBounds32 u s v w lamportPost root.pre log)
      (hEntryOwner : EntryOwner8 infos root.pre)
      (hEntryData : AspisContracts.EntryData cellBytes infos root)
      (hEntryLamports : AspisContracts.EntryLamports cellLamports infos root) : ...
```

#### B. `NestedPoolGate` (`proofs/end-to-end/E2EForestCarriedBorrow.lean`)

**Before (Pass 2, lines 184–195):** relied on 0-argument `processor.runtime_stack_height_v1 = .ok height` and `AspisContracts.RuntimePoolNestedOutcome15 pool height top`.

**After (Pass 3, `E2EForestCarriedBorrow.lean:188–200`):**
```lean
def NestedPoolGate (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => NestedPoolGate pool x ∧ NestedPoolGate pool y
  | .call ix infos sg b a s body =>
      (ix.program_id = pool →
        ∃ (env : InvocationSyscalls7) (height top : Usize),
          env.stackHeight = .ok height ∧
          solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
          height ≠ top ∧
          AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
            (.call ix infos sg b a s body)) ∧
      NestedPoolGate pool body
```
`nested_pool_call_aborts` now discharges nested Pool calls via `nested_outcome_violator7` (eliminating the stack-height constant clash between top-level Pool calls and nested Pool CPIs).

#### C. `RootClassF16P` / `TxClassF16P` & `TerminalRootAppendSound`

- **`RootClassF16P` / `TxClassF16P`** (`E2ECheckpointRootInvariant.lean:801–850`): parameterizes `RootClassF16` / `TxClassF16` by an optional `poolExtra : InvocationSyscalls7 → Execution21 → Prop` bound to the **exact same** per-invocation `env : InvocationSyscalls7` as `PoolRootEntrypointF16 env`:
  - `RootClassF16 := RootClassF16P (fun _ _ => True)` and `TxClassF16 := TxClassF16P (fun _ _ => True)` (used by Headlines 1a & 1b).
  - Headline 2 uses `poolExtra := fun env r' => TerminalRootAppendSound env pool masterBytes r'`.
- **`TerminalRootAppendSound`** (`E2ELeafTreeCore.lean:2427–2452`):
  - **Before (Pass 2)**: pinned `clock` and `rent` via 0-argument `solana_clock.Clock.Insts.Solana_sysvarSysvar.get = .ok (.Ok clock)` and `solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent)`.
  - **After (Pass 3)**: takes `(env : InvocationSyscalls7)` and pins `clock` and `rent` via `env.clock = .ok (.Ok clock)` and `env.rent = .ok (.Ok rent)`. Zero 0-argument sysvar constants.

#### D. Headlines 1a, 1b, 2, and 3

| Headline | Before (Pass 2, `fe0d706e313`) | After (Pass 3) |
| --- | --- | --- |
| **Headline 1a** (`checkpoint_root_sequence_invariant`, `E2ECheckpointRootInvariant.lean:3718`) | `hClass : ∀ t ∈ ts, TxClassF16 ... t` carrying `PoolRootEntrypointF16` (`process_instruction` + `RuntimeFaithfulPool32` + `processTrace32`) and `NestedPoolGate` (`runtime_stack_height_v1` + `RuntimePoolNestedOutcome15`). | `hClass : ∀ t ∈ ts, TxClassF16 ... t` carrying per-invocation `PoolRootEntrypointF16 env` (`processAt7 env` + ADOPTED `RuntimeFaithfulPool33 env` + `processTraceAt7 env`) and per-invocation `NestedPoolGate` (`env.stackHeight` + ADOPTED `RuntimePoolNestedOutcome15At7 env`). Zero 0-arg syscall premises. |
| **Headline 1b** (`checkpoint_root_sequence_invariant_from_initialize`, `E2ECheckpointRootInvariant.lean:3907`) | `hInitRoot : ∀ r ∈ initTx.1.instructions, r.RootSuccess ∧ PoolRootEntrypointF16 ... r` (`RuntimeFaithfulPool32`), plus `hRestClass` over `TxClassF16`. | `hInitRoot : ∀ r ∈ initTx.1.instructions, r.RootSuccess ∧ ∃ env, PoolRootEntrypointF16 env ... r` (`RuntimeFaithfulPool33`), plus `hRestClass` over per-invocation `TxClassF16`. |
| **Headline 2** (`checkpoint_tree_sequence_invariant`, `E2ELeafProvenanceInvariant.lean:4594`) | `initRoot` used `process_instruction` / `RuntimeFaithfulPool32` / `processTrace32`; `hInitTailRoots` & `hRestClass`/`hRestAppend` used `RuntimeFaithfulPool32` + `TerminalRootAppendSound` (with 0-arg `Clock.get`/`Rent.get`). | `initRoot` takes `(initEnv : InvocationSyscalls7)` with `processAt7 initEnv` / ADOPTED `RuntimeFaithfulPool33 initEnv` / `processTraceAt7 initEnv` and `hInitCopy` guarded by `initEnv.rent = .ok (.Ok rent)`; `hInitTailRoots` & `hRestClass` use `RootClassF16P`/`TxClassF16P` pairing each Pool root's `env` with `TerminalRootAppendSound env pool masterBytes`. Zero 0-arg syscall premises. |
| **Headline 3** (`checkpoint_tree_sequence_invariant_with_p2cr`, `E2ELeafProvenanceInvariant.lean:5042`) | Unchanged (depends only on `Poseidon2CRBound` and `LeafProvenanceSnapshot`; zero 0-arg syscall premises). | Unchanged (clean; zero 0-arg syscall premises). |

#### E. Re-Proved Non-Vacuity Witnesses (`proofs/end-to-end/E2EF16NonVacuityAudit.lean`)

All relative sequence witnesses were re-proved with explicit, independent per-invocation `InvocationSyscalls7` environments (and `pool_satisfier33`), with **zero** 0-argument `runtime_stack_height_v1`, `Clock.get`, or `Rent.get` hypotheses:
- **`nonvacuity_terminal_append_sound_real_call`** (`:389`): takes `env : InvocationSyscalls7` (`env.clock = .ok (.Ok clock)`, `env.rent = .ok (.Ok rent)`).
- **`nonvacuity_headline1a_single_tx`** (`ts = [tx]`, 2 threaded roots `[ckRoot, termRoot]`, `:536`): takes independent `ckEnv termEnv : InvocationSyscalls7`.
- **`nonvacuity_headline1_checkpoint_roots`** (3-tx `[initTx, ckTx, termTx]`, `:661`): takes independent `initEnv ckEnv termEnv : InvocationSyscalls7`.
- **`nonvacuity_headline2_checkpoint_tree_leaves`** (4-tx `[initTx, depTx, ckTx, termTx]`, `:828`): takes independent `initEnv depEnv ckEnv termEnv : InvocationSyscalls7` with `termEnv.clock = .ok (.Ok termClock)` and `termEnv.rent = .ok (.Ok termRent)` (zero `Clock.get` / `Rent.get`), proving `PreInitClean`, `InitializeCreatedCopyFaithful`, `RuntimeFaithfulPool33` (all 4 roots), and `TerminalRootAppendSound` (`dep`/`ck` unconditionally, `term` from single forward-run `TerminalAppendVerified`).
- Unconditional witnesses (`nonvacuity_merkle_forest_concrete_1leaf`, `p2cr_numeric_concrete_bounds`, `nonvacuity_headline3_p2cr_bound`, `nonvacuity_headline3_positive_mass`, `carried_borrow_f16_changing_state_consistent`) all re-compiled green.

---

### 9.3 Open Item 1 Scoping Plan (`APPENDPLAN=WRITTEN`)

Written in [`docs/end-to-end/TERMINAL-APPEND-PLAN.md`](TERMINAL-APPEND-PLAN.md):
- Names the exact verifier theorem chain (`handler_context19`, `concrete_result`, `runContext19_rustVerdict_true`, `deployed_acceptance_oca_lib`, `pool_encode_verifier_decode_eq`, `rust_campaign_soundness_final` / `rust_campaign_soundness_strict_d4`, `not_rustFails_extracts_valid`, `SpendRelation.Rspend` / `AppendBinding`, `R1SpendRelationExtraction.append_of_production`, `R1AppendSemantics.of_production`, `emitted_{transfer,withdrawal}_decoded_eq`, `validate_transition_of_rustAccepts`, `transitionConsistent_of_validate_transition`) and the 7 focused glue lemmas needed in a future `E2ETerminalAppendBridge.lean`.
- Documents the exact HVZK pin (`codex/hvzk-pin-20261209`) `AspisX1` `copy_residual` muting change (`a29cb399… → cd85f828…`), confirms that `AspisX2` is byte-identical and that all top-level verifier soundness and append-extraction statements/bounds are invariant, and explains why verifier-side compilation waits for the sealed HVZK object root.

---

### 9.4 Third-Pass Compile Receipts & `#print axioms` Audit

All compiles ran **strictly one at a time (`-j 1`)** on `BUILD_USER@BUILD_HOST` under `OFFLOADS/codex-e2e-f16c-20261209`, each in its own `systemd-run --user --scope -p CPUQuota=150% -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256` under `nice -n 19` with `lean -j 1 -M 7000`, layered on read-only `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (base `349d6fe1524`, 9 Dec pin `f8885630f3c`). Host free disk remained **`72 GiB`** (`≥ 60 GiB` floor) for every compile.

| Module | LOC | Exit | Wall Time | Peak RSS (KiB) | Swap | SHA-256 |
| --- | ---: | :---: | ---: | ---: | :---: | --- |
| `E2EMerkleForestModel` (unchanged) | 1,219 | `0` | `3.43s` | `1,974,628` | `0` | `f4c72fe3e6111b5856891991d88bd1138cb3a828d1c73a7a33c9bf78a7724ce9` |
| `PoolCombinedNative32` (**ported**) | 1,020 | `0` | `5.46s` | `4,831,924` | `0` | `37aab21346da3174ab55ea4f4cbfe9ea4849e2b93fa723ca9c702396e50f6286` |
| `PoolNativeLamportBounds32` (**ported**) | 333 | `0` | `2.97s` | `4,800,188` | `0` | `c1de2903354c355153acc97215a11cbf9ee64ca705700def9e3d6ca492b0d22f` |
| `PoolDispatchAndInit6` (**ported**) | 622 | `0` | `2.90s` | `4,942,016` | `0` | `654d188fc80c52bc3dc13f7a16d9b8829961b1499870f422ed829e28dd93a28f` |
| `PoolInvocationEnv7` (**ported**) | 2,107 | `0` | `5.94s` | `5,036,372` | `0` | `c4429324c7cc36bed6053a035f9bb9e0e5fec4948a30858df4c681a699ff9681` |
| `E2EForestCarriedBorrow` (updated) | 1,964 | `0` | `18.31s` | `5,368,968` | `0` | `88734a0af2cc57d95cc9eea439d3237ff71a449f88a7b0d409e01967bf05de32` |
| `E2EPoolDispatch32` (refactored) | 1,623 | `0` | `8.94s` | `5,175,268` | `0` | `edc3763087507952942285c2018f2a77fea1aed5d860ae19f52733491a827663` |
| `E2ECheckpointRootInvariant` (updated) | 3,986 | `0` | `29.39s` | `5,431,740` | `0` | `fac9712f6bdd70910f13312c234d3d2e9c217f76d64515851ca2a80895b10ba3` |
| `E2ELeafTreeCore` (updated) | 3,049 | `0` | `23.43s` | `5,259,700` | `0` | `ef4ec4e7c4828c876dadafcdd07281fefc8e2ee01068434573d9ba0b55e556b3` |
| `E2ELeafProvenanceInvariant` (updated) | 5,083 | `0` | `52.54s` | `6,155,440` | `0` | `a8023e774a9ac1aa59cdc6fdcf4a28d2c36ca3e73d24ef20242a2758e88ba42e` |
| `E2EF16NonVacuityAudit` (updated) | 1,249 | `0` | `4.39s` | `5,044,464` | `0` | `59c15cd84aef9b1b4af32c64d0589e63683b0c73ed7c48b82f9f29138face8ab` |

#### Third-Pass `#print axioms` Verification (`OFFLOADS/codex-e2e-f16c-20261209/E2EF16NonVacuityAudit.log`)

- **`FORBIDDEN_AXIOMS=0`** (`sorryAx`: 0, `Lean.ofReduceBool`: 0, `Lean.trustCompiler`: 0, new axioms: 0).
- **0-argument `processor.runtime_stack_height_v1`**: **ABSENT (`False`)** from all 24 audited theorems.
- **0-argument `solana_clock.Clock.Insts.Solana_sysvarSysvar.get`**: **ABSENT (`False`)** from all 24 audited theorems.
- **0-argument `solana_rent.Rent.Insts.Solana_sysvarSysvar.get`**: **ABSENT** from every premise, from `run32_to_run30_data_owner`, from `terminalRootAppendSound_of_forward_run`, and from `nonvacuity_terminal_append_sound_real_call` (retained only inside frozen `AspisX2`'s internal fresh-PDA creation helpers on `initialize`/`checkpoint`/`deposit`, as documented in `PoolInvocationEnv7.lean`).
- **Pure Lean logic axioms only** (`[propext, Classical.choice, Quot.sound]`):
  - `AspisE2E.LeafTreeCore.terminalAppendVerified_satisfiable_concrete`
  - `AspisE2E.F16Audit.nonvacuity_merkle_forest_concrete_1leaf`
  - `AspisE2E.F16Audit.p2cr_numeric_concrete_bounds`
- **Standard Lean logic + frozen Aeneas opaque Solana SDK stubs from `AspisX2` only** (zero `sorryAx`, zero `native_decide`, zero new axioms):
  - `AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok`
  - `AspisRefine.Pool.InvocationEnv7.pool_satisfier33`
  - `AspisRefine.Pool.InvocationEnv7.nested_outcome_violator7`
  - `AspisE2E.PoolDispatch32.processAt7_dispatch_faithful_f16`
  - `AspisE2E.PoolDispatch32.run32_to_run30_data_owner`
  - `AspisE2E.CheckpointRoots.poolRootSourceF16_of_entrypoint`
  - `AspisE2E.CheckpointRoots.initialize_of_entrypoint_magic`
  - `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant`
  - `AspisE2E.CheckpointRoots.checkpoint_root_sequence_invariant_from_initialize`
  - `AspisE2E.LeafTreeCore.terminalRootAppendSound_of_forward_run`
  - `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant`
  - `AspisE2E.LeafProvenance.checkpoint_tree_sequence_invariant_with_p2cr`
  - `AspisE2E.F16Audit.preAllocZeroState_preInitClean`
  - `AspisE2E.F16Audit.preAllocZeroState_initCopyFaithful`
  - `AspisE2E.F16Audit.nonvacuity_terminal_append_sound_real_call`
  - `AspisE2E.F16Audit.carried_borrow_f16_changing_state_consistent`
  - `AspisE2E.F16Audit.nonvacuity_headline1a_single_tx`
  - `AspisE2E.F16Audit.nonvacuity_headline1_checkpoint_roots`
  - `AspisE2E.F16Audit.nonvacuity_headline2_checkpoint_tree_leaves`
  - `AspisE2E.F16Audit.nonvacuity_headline3_p2cr_bound`
  - `AspisE2E.F16Audit.nonvacuity_headline3_positive_mass`

---

## Fourth pass (gm-e2ef16d)

Target: derive the per-terminal-root hypothesis `TerminalAppendVerified` (`proofs/end-to-end/E2ELeafTreeCore.lean`) from
verifier acceptance plus the existing soundness/extraction results, following `TERMINAL-APPEND-PLAN.md`.
Pin: the CURRENT 9 Dec pin only (`OFFLOADS/pnland-ed79a5b0bb9/stage/objects`, base `b1151deb739`); nothing here
has been built against the HVZK pin.

**Verdict: `APPEND=PARTIAL`, `NONVACUOUS=RELATIVE`.** `TerminalAppendVerified` is NOT derived. What is now proved is
the verifier-side half: for an accepted terminal run, `AppendOK` (the six conjuncts of `TerminalAppendVerified`)
holds for the verifier's own authenticated lane snapshot and proof-supplied candidate afterstate. The
Pool-side half is reduced to five named equalities (`AppendLinks`) that are not proved. The target
"`TerminalAppendVerified` discharged for every committed terminal" is therefore not established.

### 10.1 What was proved (module, theorem)

1. `proofs/end-to-end/E2EPoseidonCompressBridge.lean` (Stage 5). Pool `AspisX2` Poseidon2 compression against the
   verifier model: `absState_permute_optimized_untraced` (the emitted permutation refines `R0P.poseidonPermutation`
   on canonical states), `absDigest_poolCompress_eq_nodeCompress`, `absDigest_emptyNode_eq_frozenEmpty`,
   `empty_root_x1_eq_emptyNode`, `carryLevel_eq_digestCarry`, `bitAt_false_iff_digestBitZero`,
   `appendPathPrefix_canonical`, `absDigest_appendPathPrefix_eq_pathPrefix`, `absDigest_injective_of_canonical`.
   The previous worker's uncommitted draft (1770 lines) did not compile. Old failures: (a) the four
   `rw [← har_i col]` rewrites and the unreduced `poseidonMat4` local terms in `absState_external_linear_lazy`;
   (b) `dsimp`/`rw [spec_ok]` on the `loop.spec_decr_nat` bodies in the five phase loops (`dsimp` fails because the goal
   is not type-correct under implicit transparency); (c) `at16 current 0` literal-index elaboration;
   (d) the hand-written monadic re-association (`hLiftPre`/`hLiftSt`) of `pool_v1_tree_parent`, which did not close.
   Replacements: explicit `refine (?_ : (do ...) ⦃ _ ⦄)` restatements of each loop body with the four `hL_g`/`at4_mk_k`
   facts, and the existing `AspisRefine.PoolHash3.compression_from_cell3` (`AspisPoolHashCompressionFrame3`) in place of
   the hand re-association. The final file has 1660 lines, no `sorry`, no `native_decide`, no new axiom.
2. `proofs/end-to-end/E2ETransitionLoopShape.lean` (Stage 4, loop part). `validate_transition_loop_shape(_from_zero)`:
   if the emitted host check `validate_transition_loop` succeeds, then for every level `j ≠ carry` the candidate frontier
   cell is the empty node (when `j < carry` or the index bit is zero) or the live frontier cell. Proved by induction on
   the range with three body lemmas (`body_carry`, `body_below`, `body_above`) and a bit-extraction lemma.
3. `proofs/end-to-end/E2ETerminalAppendBridge.lean`. `AppendOK` (the predicate of `TerminalAppendVerified` for an
   explicit previous tree; `terminalAppendVerified_iff_appendOK` is `Iff.rfl`), `validate_transition_next_index`
   (candidate index = live index + 1), `shape_of_validate_transition`, `append_ok_of_binding`
   (`SpendRelation.AppendBinding` of the decoded public + canonicality + non-carry shape gives `AppendOK`),
   and `append_ok_of_emitted_withdrawal` / `append_ok_of_emitted_transfer` (assembly for the two emitted public variants,
   including the capacity bound from `TransitionConsistent`).
4. `proofs/end-to-end/E2ETerminalAppendRun.lean`. `runContext19_verifier_append`: from `RunContext19 dc lc run c`, the
   runtime SHA-256 row (`rustVerdict`), `EntryImage c input`, `parsePublic input.statement.pubBytes = some decoded` and
   `Rspend decoded w`, there are `req_v`, `auth`, `scanned` with `decode ... c.data = ok (Ok req_v)` and
   `AppendOK ⟨auth.live_snapshot.next_pair_index.val, _, frontierAt auth.live_snapshot.frontier⟩ (pairOfX1 req_v)
   scanned.candidate_afterstate.next_pair_index.val ... next_root ... next_frontier`.
   `runContext19_terminalAppendVerified_modulo_links` adds the Pool request identification (reusing
   `AspisE2E.CodecBridge.pool_encode_verifier_decode_eq`, no new codec hypothesis) and concludes
   `∀ after, AppendLinks inputs.lane after auth scanned → TerminalAppendVerified inputs.lane inputs.request after`.
5. `proofs/end-to-end/E2ETerminalAppendNonVacuity.lean`. `nv_loop_shape_witness` instantiates the Stage 4 shape lemma on
   the existing honest withdrawal statement `nvEmittedPub d` (`AspisBlitzRustNV2Statement`), so the loop premise is exhibited.

### 10.2 Before / after

Before (`E2ELeafTreeCore.lean`, unchanged): `TerminalAppendVerified lane req afterstate` is a bare hypothesis of
`terminalRootAppendSound_of_forward_run` (`hAppend`), with C1 (capacity), C2 (canonical pair), C3 (index + 1),
C4 (root), C5 (carry cell), C6 (non-carry cells) all assumed.

After, verifier side, proved: C1 from `TransitionConsistent` (host check), C3 from `validate_transition` (`checked_add`),
C6 from `validate_transition_loop`, C2 from the canonical public bytes plus `poolCompress_spec`, C4 and C5 from
`AppendBinding` (extracted inside `Rspend`) through the Stage 5 bridge and injectivity on canonical words.

After, Pool side, NOT proved (the named residual `AppendLinks lane after auth scanned`):
(L1a) `lane.tree.next_leaf_index.val = auth.live_snapshot.next_pair_index.val`;
(L1b) `frontierAt lane.tree.frontier = frontierAt auth.live_snapshot.frontier`;
(L2a) `after.next_pair_index.val = scanned.candidate_afterstate.next_pair_index.val`;
(L2b) `after.next_root = scanned.candidate_afterstate.next_root`;
(L2c) `after.next_frontier = scanned.candidate_afterstate.next_frontier`.
L1 needs the verifier's `owned` lane account to decode (in `AspisX1`) to the same lane state as the Pool's
`load_terminal_inputs_v1` (in `AspisX2`); L2 needs the verifier result encoder against the Pool's
`decode_pool_v1_pair_forest_terminal_result_v1` (a result-side analogue of `pool_encode_verifier_decode_eq`).
Also not done: connecting the forward-run hypotheses of `TerminalRootAppendSound` (`prepareTrace`, `verifyTrace`,
`AuthenticatedPairForestResultV1::value`) to a `RunContext19` (the plan's Stage 1 adapter through `handler_context19`).
`TerminalRootAppendSound` is therefore unchanged and `checkpoint_tree_sequence_invariant` still carries it.

Assumptions: discharged, none of the Headline premises. Added to the new theorems, all pre-existing in kind: the
`AspisContracts` rows and `RuntimeSha256Value.digest H` of `runContext19_rustVerdict_true`, and the extractor output
`Rspend decoded w`. Retained: the five `AppendLinks` equalities, the Poseidon2 collision-resistance assumption of
Headline 3, `ContractNe`-class rows already in `E2ERequestCodecBridge`.

### 10.3 Probability statement

No new probability bound is claimed or composed. `runContext19_verifier_append` is a deterministic theorem that takes the
extractor output `Rspend decoded w` as a hypothesis. In the campaign setting that hypothesis is supplied on the event
`¬ rustFails` by `AspisE2E.Verifier.not_rustFails_extracts_valid`, i.e. the same extraction event that
`rust_campaign_soundness_strict_d4` bounds by `(Q + k) / 2^100` (and the M-F1-3 figure `(Q+k)/2^100 + 6(Q+1111k)^2/2^256`).
The statement "except on that event, every committed terminal's afterstate is the correct append" is NOT yet a theorem:
it needs the `AppendLinks` equalities, the forward-run adapter, and the host-parametricity refactor
(`process_pair_forest_terminal_with_host_v1`, see `E2ESplCustodyBridge.lean` header) that lifts several Pool roots into one
random-oracle campaign. When composed it must reuse that event, not add a second one.

### 10.4 Quantifier audit (new statements)

* `runContext19_verifier_append` / `..._modulo_links`: every record is tied to the single run. `dc lc run c` are tied by
  `hrc : RunContext19 dc lc run c`; `input` by `himg : EntryImage c input`; `decoded` by `hd` (parse of that input's public
  bytes); `w` by `hr : Rspend decoded w`; `inputs` by `hload` (load from `run.program/accounts/data`). `req_v`, `auth`,
  `scanned` are existentially produced from `hrc` (via `concrete_result` and `validate_asq8_success`), not universally
  quantified. The only universal quantifiers over free records are `H` (the oracle, constrained by the `RuntimeSha256Value`
  row, as in `runContext19_rustVerdict_true`) and `after` in the `AppendLinks → TerminalAppendVerified` implication, which
  is a premise-guarded implication and not a claim about arbitrary afterstates.
* `append_ok_of_emitted_*`: `sp` is tied to `(p, t)` by `hsp`, `mpub` by `hpub`, `decoded` by `hd`.
* `validate_transition_loop_shape`: universal over `j < 20, j ≠ carry`, with the loop result as premise; no free state.
* `AppendOK` is not quantified over all states; satisfiability is the unconditional
  `terminalAppendVerified_satisfiable_concrete` (`AppendOK` and `TerminalAppendVerified` are definitionally the same).

### 10.5 Non-vacuity

`RELATIVE`. Exhibited: (a) `AppendOK`/`TerminalAppendVerified` is satisfiable for any valid lane and request
(`terminalAppendVerified_satisfiable_concrete`, third pass); (b) the Stage 4 premise (`validate_transition_loop ... = ok (Ok ())`)
holds at a real-shaped honest withdrawal and the shape conclusion is computed (`nv_loop_shape_witness`, via the existing
`nv_transition_consistent`). NOT exhibited: one real-shaped terminal satisfying the full premise set of
`runContext19_verifier_append` at once (`RunContext19` together with `EntryImage`, `parsePublic` and `Rspend`); the joint
satisfier of the run context and the extractor output is the next non-vacuity deliverable.

### 10.6 Re-check on HVZK

The final target is the HVZK pin (`codex/hvzk-pin-20261209`). The cone root `OFFLOADS/hvzk2-20261209/cone-root` exists
but had no `paths.txt` when this was written, so NOTHING was re-compiled against it. The verifier-version-specific inputs
below are named; the only statement possible today is a static text comparison of the extracted sources between this
branch and `codex/hvzk-pin-20261209` (not a compile, not a proof):

| Input | Where | Static text status on the HVZK branch |
| --- | --- | --- |
| `validate_transition`, `validate_transition_loop(.body)`, `bounded_append_carry`, `empty_root` | `AspisX1/Funs.lean` (lines 17239, 19017-19180) | outside every diff hunk; `Funs.lean` differs only in lines 12390-13237 and 20168-22811 (`copy_residual`, `COPY_LINKS` and source-line comments) |
| authenticated lane read, `scan_proof_buffer`, `validate_asq8`, `decode ..._request_v1` | `AspisX1/Funs.lean` (around 37242, 37474, 37580) | outside every diff hunk |
| `AspisX1/Types.lean` | structures of `PoolV1PairLiveSnapshotV1`, `AfterstateV1`, `ScannedAsqaProof` | only source-line comments differ (8 lines) |
| `AspisX2` (all pool-side modules) | `proofs/extracted/pool-v2-notes` | no diff |
| `transitionConsistent_of_validate_transition`, `validate_transition_of_rustAccepts` | `AspisBlitzRustConvW14Step1/W15Filter.lean` | file text unchanged on the branch, but both depend on compiled objects that import the changed `copy_residual` cone; must be re-compiled |
| `runContext19_rustVerdict_true` (`deployed_acceptance_oca_lib`), `not_rustFails_extracts_valid`, `concrete_result`, `validate_asq8_success`, `emitted_*_decoded_eq`, `SemBFact_bounded_append_carry`, `SemBFact_empty_root` | existing E2E and soundness modules | same: text unchanged, objects must be rebuilt |

Whether the HVZK `copy_residual` change can affect each: it cannot change the text of the pre-check functions or the
adapter (static check above). It can only enter through the proofs `rustVerdict` and the extractor (`Rspend`), whose
statements are unchanged per the plan. Action when the root has `paths.txt`: recompile, in this order and one at a time,
`E2ERequestCodecBridge`, `E2EVerifierSoundness`, `E2ESplCustodyBridge`, `E2EPoseidonCompressBridge`,
`E2ETransitionLoopShape`, `E2ETerminalAppendBridge`, `E2ETerminalAppendRun`, `E2ETerminalAppendNonVacuity`
(the two Pool-only modules `E2EPoseidonCompressBridge` and `E2ETransitionLoopShape` use no HVZK-changed theorem), then
the `#print axioms` lines below.

### 10.7 Fourth-pass compile receipts and `#print axioms`

Host: build host, root `OFFLOADS/codex-e2e-f16d-20261209`, one Lean process at a time, each in its own
`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, `lean -j 1 -M 7000`,
`LEAN_PATH` = own `obj` + `OFFLOADS/codex-e2e-f16c-20261209/obj` (read-only) + `OFFLOADS/pnland-ed79a5b0bb9/stage/objects`.
No cone, full or manifest replay. Host free disk 71 GiB (at least 60 GiB floor). Source revision = the commits that add each file
(see `git log`); times below are the final successful compile; a number of earlier failing compiles (about 25 for the first
module, a few for the others) were run while fixing.

| Module | LOC | Exit | Wall | Peak RSS KiB | Swap | SHA-256 |
| --- | ---: | :---: | ---: | ---: | :---: | --- |
| `E2EPoseidonCompressBridge` | 1660 | 0 | 27.62 s | 5,492,160 | 0 | `f0997bcd9445d514aec058443f00c2fcba84e7711de0c0311548b920e123e141` |
| `E2ETransitionLoopShape` | 314 | 0 | 3.54 s | 5,011,680 | 0 | `36d488d8308670f90c1ce1fb8b912d1cec3d44b487ae19d22e153d7737081fcf` |
| `E2ETerminalAppendBridge` | 305 | 0 | 3.11 s | 5,212,040 | 0 | `80285bc0fd1e2b2bcd9ea49800823762acb3e51df9d8fc5430b4a048554c8452` |
| `E2ETerminalAppendRun` | 237 | 0 | 2.44 s | 5,212,900 | 0 | `18f687fdeacd7c4c78c26f3d76f1759d6a762e29c1cfdf0b21d7f0b07fc5427a` |
| `E2ETerminalAppendNonVacuity` | 47 | 0 | 2.05 s | 5,194,060 | 0 | `8f8b814dbfcb52398828f59a3e68fbdea1cbd6ba6b8e81a908ff11e6ba277ffb` |

`#print axioms` (logs in the root above):
* Standard only (`propext`, `Classical.choice`, `Quot.sound`): `absDigest_injective_of_canonical`,
  `absState_permute_optimized_untraced`, `absDigest_poolCompress_eq_nodeCompress`, `absDigest_emptyNode_eq_frozenEmpty`,
  `empty_root_x1_eq_emptyNode`, `absDigest_appendPathPrefix_eq_pathPrefix`, `validate_transition_loop_shape_from_zero`,
  `validate_transition_next_index`, `shape_of_validate_transition`, `append_ok_of_binding`,
  `append_ok_of_emitted_withdrawal`, `append_ok_of_emitted_transfer`, `nv_loop_shape_witness`
  (`carryLevel_eq_digestCarry`: `propext`, `Quot.sound`).
* Standard plus the same frozen Aeneas opaque Solana SDK stubs that `runContext19_rustVerdict_true` already carries
  (`AspisX1.set_return_data_v1`, `solana_hash.Hash`, `solana_pubkey.Pubkey`, `solana_sha256_hasher.hashv`, ...):
  `runContext19_verifier_append`, `runContext19_terminalAppendVerified_modulo_links`.
* `sorryAx`: absent from every audited theorem. `Lean.ofReduceBool`/`native_decide`: absent. New axioms: none.
  `terminalAppendVerified_of_appendOK_and_links` and `AppendLinks`-based statements: standard axioms only.

Reused without re-running: the modules of the third pass and their receipts (section 9.4); `E2EVerifierSoundness`,
`E2ERequestCodecBridge`, `E2ESplCustodyBridge`, `E2ENativeDebitsJoin` objects already in this root from the first worker's
compiles (source hashes checked equal to the worktree).

### 10.8 Next concrete deliverables

1. L1: lane decode equality between `AspisX1` `validate_asq8` (authenticated lane from `owned`) and `AspisX2`
   `load_terminal_inputs_v1` on the same account bytes.
2. L2: result codec bridge (`encode_pool_v1_pair_forest_terminal_result_v1` of the verifier, `decode_..._result_v1` of the Pool).
3. The forward-run adapter from `prepareTrace`/`verifyTrace`/`AuthenticatedPairForestResultV1::value` to `RunContext19`.
4. A joint real-shaped satisfier of `RunContext19`, `EntryImage`, `parsePublic`, `Rspend`.
5. After the HVZK root has `paths.txt`: the recompile list of 10.6.

## Fifth pass (e2ef16e)

Target: close what the fourth pass left open, in the stated order. Pin: the CURRENT 9 Dec pin only
(`OFFLOADS/pnland-ed79a5b0bb9/stage/objects`); nothing here was built against the HVZK pin.

**Verdict: `LINKS=PARTIAL`, `ADAPTER=PROVED`, `APPEND=PARTIAL`, `SATISFIER=NO`.**
`TerminalAppendVerified` is now derived from verifier acceptance of the root's own forward run. The derivation
is conditional on three named premises that are not discharged here, and the shared-bytes premise is a runtime
fact that no codec theorem can supply. `TerminalRootAppendSound` is no longer a premise of Headline 2 in the new
corollary; it is replaced by the per-root premise `TerminalRootAcceptanceSupport`.

### 11.1 What was proved (module, theorem)

1. `proofs/end-to-end/E2ELaneCodecBridge.lean` (AppendLinks part (a), codec level).
   `pool_verifier_lane_tree_eq`: if the Pool's lane decoder (`decode_lane_account_from_program_invariant_v1`,
   all three of its branches, through `decode_lane_bytes_from_program_invariant_v1`) read the bytes `data`, and the
   verifier's `decode_lane_from_pool_release data = .ok (.Ok l1)`, then `lane2.tree.next_leaf_index`, `root` and
   `frontier` equal those of `l1.tree`. No contract hypothesis. The two decoders are related through one common
   byte image (`TreeFacts`: header slices at offsets 8..16, 16..48, and twenty node slices `48 + 32 i`), proved from
   both sides with loop inductions `l1_loop` (`lane_frontier_loop`) and `l2_loop` (`..._invariant_v1_loop`) and the
   identification `digest_dec_ok` of the two `decode_digest_canonical` functions. Also `load_inputs_lane_read`
   (`load_terminal_inputs_v1` success gives the lane-account read of `accounts[2]`), `auth_lane_bytes`
   (`authenticate_asq8_accounts` success gives `accounts[3]` bytes, `selected_lane` and `live_snapshot`), and the
   composite `lane_links_of_shared_bytes`, whose only non-codec premise is
   `LaneBytesShared ai2 la`: whatever the Pool's `try_borrow_data` guard exposes for `ai2` is what the verifier's
   `OwnedAccount.data la` holds. That is the Rc/RefCell identity across the CPI (`dc` carrier map and
   `S2TrustedSdkBorrow.poolAccountInfoClone`); it is NOT proved and not a codec fact.
2. AppendLinks part (b), result codec. Already proved on the pin as `AspisRefine.Payment.Codecs.result_codec_roundtrip`
   (`result_codec_agreement`, zero hypotheses); it is used in `terminalAppendVerified_of_forward_run_acceptance`.
3. `proofs/end-to-end/E2EForwardAdapter.lean` (forward-run adapter).
   `forward_run_context19`: from `load_terminal_inputs_v1 pool infos data = .ok (.Ok inputs)` and
   `verifyTrace pool infos inputs layout slot () l1 = .ok ((.Ok verified, host1), l2)` (the hypotheses of
   `TerminalRootAppendSound`) it builds `RunContext19 dc lc ⟨pool, infos, data, slot, rent, (), ()⟩ c`, the
   verifier's 792-byte output `bytes` with `stage2_owned c... = .ok (.Ok bytes)`, and
   `decode_pool_v1_pair_forest_terminal_result_v1 (Array.to_slice bytes) = .ok (.Ok verified.authenticated.value)`.
   Uses `AspisRefine.Pool.Combined30.verifyTrace_simulation` (trace to fixed host), the new
   `runtime_acceptance_decode` and `terminal_verifier_accepts_decode` (copies of `runtime_acceptance_call` and
   `terminal_verifier_accepts` that also expose the decode of the SAME returned vector). Premises: the SDK rows of
   `handler_context19` (`invokeForReturnData` boundary, `poolPubkeyEq`).
   The M-F1-3 `oracleTerminalHost` machinery was not needed: the fixed-host route through the existing
   `verifyTrace_simulation` is shorter and avoids porting `E2ENativeDebitsJoin`.
4. `proofs/end-to-end/E2EAppendDischarge.lean`.
   `validate_asq8_success_auth` (`validate_asq8_success` plus the `authenticate_asq8_accounts` equation),
   `runContext19_verifier_append_ext` (the fourth-pass theorem with the extra outputs the links need: the
   authentication equation, `encode (statementResult st) = bytes`, `(statementResult st).verified_afterstate =
   scanned.candidate_afterstate`), and
   `terminalAppendVerified_of_forward_run_acceptance`: `TerminalAppendVerified inputs.lane inputs.request
   result.verified_afterstate` from the forward run plus `hExtract` and `hshared` below.
5. `proofs/end-to-end/E2ETerminalRootAcceptance.lean`. `ExtractedAt`, `SharedAt`,
   `TerminalRootAcceptanceSupport`, and `terminalRootAppendSound_of_acceptance`:
   `TerminalRootAcceptanceSupport dc lc pool env r → TerminalRootAppendSound env pool masterBytes r`.
6. `proofs/end-to-end/E2EHeadline2Acceptance.lean`. `rootClassF16P_mono`, `txClassF16P_mono`, and
   `checkpoint_tree_sequence_invariant_acceptance`: Headline 2 (`checkpoint_tree_sequence_invariant`) with the two
   class premises `hInitTailRoots` and `hRestClass` stated for `TerminalRootAcceptanceSupport accDc accLc pool`
   instead of `TerminalRootAppendSound`; the conclusion is the original one, copied from the source text.

### 11.2 Before / after

Before (fourth pass): `TerminalAppendVerified lane req afterstate` reduced to `AppendOK` for the verifier's own
objects plus five unproved equalities `AppendLinks`, and `TerminalRootAppendSound` was an open premise of Headline 2.

After: for a terminal Pool root's forward run,
`TerminalAppendVerified inputs.lane inputs.request result.verified_afterstate` follows from
(i) `hExtract`: for the verifier context `c` of that run (`RunContext19 dc lc run c`), `∃ input decoded w,
EntryImage c input ∧ parsePublic input.statement.pubBytes = some decoded ∧ Rspend decoded w`;
(ii) `hshared`: `LaneBytesShared` for the Pool's `accounts[2]` and the verifier's `c.accounts[3]`;
(iii) the retained rows: `invokeForReturnData` boundary and `poolPubkeyEq` (as `handler_context19`),
`chunksExactU8`, `tryReserveExact`, `RuntimeSha256Value.digest H` (as `runContext19_rustVerdict_true`).
Links status: (L1a) and (L1b) proved from the codec theorem plus (ii); (L2a), (L2b), (L2c) proved outright.
Discharged: the five `AppendLinks` equalities (L1 modulo (ii)); the forward-run adapter; the Pool request, lane and
result identifications. Retained: (i), (ii), (iii), the Poseidon2 collision-resistance assumption of Headline 3.
Added: none beyond (i) and (ii), which are stated as premises of the new theorems, not as axioms.
Changed: `TerminalRootAppendSound` is no longer a hypothesis of `checkpoint_tree_sequence_invariant_acceptance`;
`TerminalRootAcceptanceSupport` (i)+(ii) replaces it, per root and per forward run.

### 11.3 Probability statement

No new bound. `hExtract` is the extraction event of M-F1-3: on `¬ rustFails`, `AspisE2E.Verifier.not_rustFails_extracts_valid`
gives `decoded`, `w`, `Rspend decoded w` for every accepted submission, with `EntryImage c (callerImage d c)` from
`stage2_entry_ok_rustVerdict_true`. The statement "except on the event bounded by `(Q+k)/2^100 + 6(Q+1111k)^2/2^256`,
every committed terminal's afterstate is the correct append" is therefore the composition of
`terminalAppendVerified_of_forward_run_acceptance` with that existing event; it is NOT stated as a single theorem
here, because the campaign statement needs the host-parametric lift (`process_pair_forest_terminal_with_host_v1`,
see `E2ESplCustodyBridge.lean` header) that lifts several Pool roots into one oracle campaign. When composed it must
reuse that event, not add a second one. The shared-bytes premise (ii) is not a probabilistic event.

### 11.4 Quantifier audit (new statements)

* `pool_verifier_lane_tree_eq`: `account`, `lane2`, `l1`, `data` tied by `PoolLaneReadAt account lane2 data` and
  `decode_lane_from_pool_release data = .ok (.Ok l1)`; no free record.
* `lane_links_of_shared_bytes`: `inputs` by `hload`, `auth` by `hauth`; `hshared` quantifies only over `ai2`, `la`
  that are tied to `Slice.index_usize accounts 2#usize` and `Slice.index_usize owned 3#usize`.
* `forward_run_context19`: `verified`, `inputs`, `layout`, `host1`, logs by the two equations; `rent` appears only in
  the unused field of the `PaymentRun19` record (`RunContext19` does not read `rent`, `before`, `after`; they are `(),()`).
* `terminalAppendVerified_of_forward_run_acceptance`: every forward-run object is tied by `hload`, `hver`, `hAuth`;
  `hExtract` and `hshared` quantify over `c` with `RunContext19 dc lc run c` for THIS run only.
* `TerminalRootAcceptanceSupport` is guarded by `ix.program_id = pool`, `env.clock`, `env.rent` for the root's own
  `infos` and `ix.data`; there is no `∀` over layouts, accounts or states.
* `checkpoint_tree_sequence_invariant_acceptance` adds the binders `accD accAny accReserve accDc accLc accResp
  accBoundary accH accRuntime`; `accBoundary` is the `invokeForReturnData` row at
  `invoke := verifierInvocation (ConcreteVerifierAccepts accDc accLc) accResp` (the same kind of row as `verifierBoundary`).

### 11.5 Non-vacuity

`NO` (joint satisfier not produced). Satisfiability of the conclusion is the third-pass
`terminalAppendVerified_satisfiable_concrete`. NOT exhibited: one real-shaped terminal that satisfies
`RunContext19`, `EntryImage`, `parsePublic` and `Rspend` together, nor `LaneBytesShared` at a real call.
Blocker: the M-F1-3 active-debit witnesses (`E2EAudit.lean`) are Pool-side withdrawals that construct the physical
debit, not a verifier acceptance trace with `dc`/`lc` cell maps and a populated lane snapshot; building one needs an
explicit `DataCells` map for the eight CPI accounts, the verifier accepting the exact `requestBytes` (the existing
`AspisBlitzRustNV*` fixtures are on a different request), and an `Rspend` witness for the emitted public. Each of
these exists separately; the joint instance was not assembled.

### 11.6 Re-check on HVZK

Static text status is as in 10.6 (`AspisX2` unchanged; `AspisX1` differs only in `copy_residual` areas). The new
modules use these verifier-version-specific inputs, all by name: `decode_lane_from_pool_release`,
`lane_frontier(_loop,_node)`, `decode_digest_canonical`, `authenticate_asq8_accounts`
(`AspisX1/Funs.lean`, outside the HVZK diff hunks of 10.6, same lines as the fourth pass lists), plus
`AspisRefine.Payment.Codecs.result_codec_roundtrip` and `AspisRefine.Pool.Combined30.verifyTrace_simulation`
(existing modules, objects must be rebuilt). Recompile order after the HVZK root has `paths.txt`, one at a time:
the eight modules of 10.6, then `E2ELaneCodecBridge`, `E2EForwardAdapter`, `E2EAppendDischarge`,
`E2ETerminalRootAcceptance`, `E2EHeadline2Acceptance`.

### 11.7 Fifth-pass compile receipts and `#print axioms`

BUILD_HOST, root `OFFLOADS/codex-e2e-f16e-20261209`, one Lean process at a time, each in its own
`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, `lean -j 1 -M 7000`,
`LEAN_PATH` = own `obj` + `codex-e2e-f16d-20261209/obj` + `codex-e2e-f16c-20261209/obj` (read-only) +
`pnland-ed79a5b0bb9/stage/objects`. No cone, full or manifest replay. Host free disk 69 GiB (floor 60 GiB).
Final successful compile of each module (earlier failing compiles, about 60 in total, were run while fixing):

| Module | LOC | Exit | Wall | Peak RSS KiB | Swap | SHA-256 |
| --- | ---: | :---: | ---: | ---: | :---: | --- |
| `E2ELaneCodecBridge` | 1236 | 0 | 6.90 s | 4,621,040 | 0 | `e6f73936aa1759cc8346a5a2e6458b36c931d5cf2fa3c050002fb8fd93e14e04` |
| `E2EForwardAdapter` | 245 | 0 | 3.03 s | 5,228,636 | 0 | `aea96a0bd6e02f1eceb31dd6b22f98b261673bfade5f3a4ff224b0abdb3707bd` |
| `E2EAppendDischarge` | 284 | 0 | 3.21 s | 5,230,668 | 0 | `374890a4fdd89344fe1170f492d2ff22f115b4a46ff54aece80b976b4e404309` |
| `E2ETerminalRootAcceptance` | 77 | 0 | 2.19 s | 5,215,800 | 0 | `aed2a824c54b69abc13c6e28ecc586b5979f34f3a6720dd0c4046f08d1b541ca` |
| `E2EHeadline2Acceptance` | 199 | 0 | 2.34 s | 5,229,188 | 0 | `3a324f5184be395a99219a3e2cc50ad517190cea2b42a4626e9a7678bb53be96` |

Failure record: the first compile of `E2EHeadline2Acceptance` was killed at 8.3 GB RSS (`lean::memory_exception`), wall 79 s.
Cause: the copied statement lacked the file-level `set_option backward.isDefEq.respectTransparency false` (and `.types`)
that `E2ELeafProvenanceInvariant.lean` uses, so the 68-argument `exact` unified under default transparency. It was not
rerun unchanged: the two options were added (the rows `Classical.propDecidable` and `local notation "solana"` copied too)
and it then compiled at 5.2 GB.

`#print axioms` (in the logs): every audited theorem lists only `propext`, `Classical.choice`, `Quot.sound` plus the
frozen Aeneas opaque Solana SDK stubs that `runContext19_rustVerdict_true` already carries
(`solana_pubkey.Pubkey`, `AspisX2.alloc.rc.Rc`, `AspisX2.core.cell.Ref`, `AspisX2.core.cell.RefCell`,
`AspisX2.solana_account_info.AccountInfo.try_borrow_data`, `AspisX2.core.cell.Ref.Insts.CoreOpsDerefDeref.deref`,
`AspisX1.solana_pubkey.Pubkey.create_program_address`, `...to_bytes`, `...new_from_array`, `AspisX1.core.hint.black_box`,
`solana_hash.Hash`, `solana_sha256_hasher.hashv`, `AspisX1.set_return_data_v1`, ...). `sorryAx`: absent. `ofReduceBool`/`native_decide`: absent.
New axioms: none.

Reused without re-running: all modules of the fourth pass and their receipts (section 10.7).

### 11.8 Remaining

1. (ii) `LaneBytesShared`: identify the Pool's borrow guard bytes of `accounts[2]` with the verifier's snapshot of
   `owned[3]` through `poolAccountInfoClone`, the `dc` carrier map and `owned.snapshot`.
2. (i) is the extraction event; composing the probabilistic statement needs the host-parametric multi-root lift.
3. The joint real-shaped satisfier (11.5).
4. Recompile on the HVZK root (11.6).

## Sixth pass (e2ef16f)

Target: exhibit one real-shaped terminal satisfying the whole premise set of
`checkpoint_tree_sequence_invariant_acceptance`, and settle `LaneBytesShared`. Current 9 Dec pin only.

**Verdict: `SATISFIER=NO` (not exhibited, no counterexample found), `LBS=NEW-ROW`.**
No unsatisfiable combination of the premises was found either; that is not a proof that none exists.

### 12.1 What was proved

`proofs/end-to-end/E2ELaneBytesCarried.lean`, `laneBytesShared_of_carried_rows`: `LaneBytesShared ai2 la` from the
adopted rows `PoolBorrowCarried`, `tryBorrowData`, `refDeref` plus four premises (carrier compatibility
`cellBytes1 (dc ai2.data) = cellBytes2 ai2.data`, `a3.data = dc ai2.data` for the snapshotted verifier account,
`entryDomain a3`, and success of `OwnedAccount.data la`). Uses `AspisRefine.Adapter.snapshot_data`. The adopted rows
alone do NOT imply `LaneBytesShared`: no row relates the two packages' cell interpretations through `dc`. Full
analysis and a proposed row text (not adopted): `docs/end-to-end/LANE-BYTES-SHARED.md`.
Before/after: `hshared` stays a premise of the fifth-pass theorems; it can now be replaced by the compatibility row
and the account-identification fact (2), the second of which is not yet proved.

### 12.2 Why no joint satisfier (premise-by-premise)

* `RunContext19 dc lc run c` unfolds to Pool `load_terminal_inputs_v1` and `verify_terminal_v1` success on the
  run's `AccountInfo`s, and `ConcreteVerifierAccepts dc lc ix infos returned`, i.e. verifier `stage2_owned`,
  `r1_pool_adapter.process` and `process_r1_cost_probe_instruction` all returning success on the CPI snapshot.
  Every account read in both packages goes through opaque SDK constants (`AccountInfo.try_borrow_data`,
  `Ref.deref`, `Rc`, `RefCell`; they appear in every `#print axioms` of this directory). A concrete
  `AccountInfo` therefore has no computable reads: any witness is relative to rows that interpret those cells
  (`PoolBorrowCarried`, `tryBorrowData`, `refDeref`, `poolAccountInfoClone`, the CPI frame rows) applied to a concrete
  cell interpretation, and then to a `dc` satisfying the missing compatibility row of 12.1.
* `Rspend` and `EntryImage` at the verifier input need the verifier to accept a real 55,815-byte proof read from the
  buffer account. `proofs/completeness/real-prover-link` (`CpAlignFinalComposed`, `CpAlignFinalAdopted`) proves that
  the honest prover's published bytes are accepted by the `AspisX1` stage verifier, but its own README classifies the
  composed result as REDUCED, not established (premises `ModelCoreAlign`/`VerifBridgeInputs`, `hwallet`,
  `DigestAgree`, allocation rows), and its conclusion is about the verifier stage on the proof bytes, not about
  `paymentOwnedEntry` on a seven-account snapshot with the lane/master/checkpoint/registry accounts populated.
* The existing real-shaped objects are separate: `nvEmittedPub d` (fourth pass, verifier public side, live index 0),
  the M-F1-3 active-debit Pool witnesses (`E2EAudit.lean`, Pool side, physical debit), the completeness acceptance chain
  (prover bytes). No existing theorem joins them on one `PaymentRun19` with a populated `dc`/`lc`. Building the join is
  the same work as discharging the completeness-chain premises on a Pool-side account image; it was not started because
  those premises are open, and a witness that assumed them would only restate them.
* Nothing was evaluated by kernel reduction; no concrete large term was built.

So the answer to "does the premise set have a witness" stays: satisfiability of the conclusion is exhibited
(`terminalAppendVerified_satisfiable_concrete`), satisfiability of the whole premise set is not. The three
missing joints, in order: (a) the carrier-compatibility row and account identification of 12.1; (b) a Pool-side
`PaymentRun19` with `HandlerSuccess19` on the honest withdrawal's accounts (M-F1-3 data) with an explicit
`DataCells` for the eight CPI accounts; (c) verifier acceptance of that snapshot with `nvEmittedPub d` as its public,
which needs the completeness-chain premises.

### 12.3 Probability statement, quantifier audit, HVZK

No new bound, no change to Headline statements. The new theorem has no free record: `la` is tied to `a3` by `hs`,
`a3` to `ai2` by `hsnap_acct`. HVZK: the module imports `AspisAdapterSnapshot` and `AspisPaymentConcrete`
(existing modules; objects must be rebuilt on the HVZK root); recompile it after the eight modules of 10.6.

### 12.4 Receipts

BUILD_HOST, root `OFFLOADS/codex-e2e-f16e-20261209`, one Lean process, own systemd user scope
(`MemoryHigh=6G MemoryMax=8G MemorySwapMax=0`), `lean -j 1 -M 7000`. Host free disk 69 GiB. No cone, full or manifest replay.

| Module | LOC | Exit | Wall | Peak RSS KiB | Swap | SHA-256 |
| --- | ---: | :---: | ---: | ---: | :---: | --- |
| `E2ELaneBytesCarried` | 59 | 0 | 1.74 s | 4,453,512 | 0 | `3666f815487a8726879f35acd8c474d714db923de86516e3a627e8fe2d93cbee` |

The first compile failed (exit 1, unknown identifier `AspisRefine.Payment.DataCells`, missing import
`AspisPaymentConcrete`); fixed by the import. `#print axioms`: propext, Classical.choice, Quot.sound and the frozen
opaque SDK constants listed in 11.7; no sorryAx, no native_decide.

### 12.5 Remaining

1. Owner decision on the row in `LANE-BYTES-SHARED.md` section 5; then prove `hsnap_acct` from `verify_terminal_v1`.
2. The joint satisfier (12.2 joints a to c).
3. Multi-root host-parametric lift (11.8 item 2) and HVZK-root recompile.

## Seventh pass (e2ef16g)

Target: exhibit one real-shaped committed terminal satisfying the whole premise set of
`checkpoint_tree_sequence_invariant_acceptance`, using the completeness theorem for the verifier side (a bound below 1 gives an
accepting run). Current 9 Dec pin only.

**Verdict: `SATISFIER=NO` (not exhibited; no unsatisfiability proof either), `BRIDGE=NAMED` (two of the bridge pieces proved,
the rest named below).** The idea does not close, for a reason that is now a theorem: see 13.2.

### 13.1 What was proved

All in `proofs/end-to-end/`, compiled on the build host (13.6), axioms in 13.6.

1. `E2ECompletenessExists.lean`.
   * `CpAlign.exists_oracle_not_of_lazyMean_lt_one`: for a finite oracle program `p`, if `lazyMean p (fun _ => none) (fun v => ind (Q v)) < 1`
     then `∃ H, ¬ Q (eval H p)`. Proof: `AspisR1.AllAddressFiatShamir.lazyMean_mono_of_eval` against the constant `1`, and `FS.lazyMean_const`.
   * `CpAlign.freshWallet_published_oracle_exists_transfer` and `..._withdrawal`: take exactly the binders (55 parenthesised groups) of
     `emitted_freshWallet_complete_and_x1_verifies_{transfer,withdrawal}_adopted` (generated from its text) and conclude
     (i) `∃ H, EmittedCallPublished c st failure pc H` (from `33/10000 < 1` and the pointwise clause `¬Published H -> exhausted`);
     (ii) `∀ H, DigestAgree HostSha256 (dig H) () () -> ¬ exhausted at H -> ∃ packed, packed.val.length = 55815 ∧ AspisX1 verify_unobserved (dig H) (trPublic (publicOf32 ..)) (deref packed) () = ok (.Ok ())`.
     Conjunct (i) mentions no `DigestAgree`; (ii) is the adopted conclusion restated at non-exhausted oracles.
2. `E2EStage2VerifyBridge.lean`, the verifier step of `r1_pool_adapter.owned.stage2_owned` (`Funs.lean` line 37932 ff.):
   * `buffer_proof_slice`: a buffer account whose bytes are `pre ++ packed` (688 + 55,815) gives `Slice.index [688, 56503) = ok packed`.
     For the completeness output, `published.proof.val = preBytes.val ++ packed.val` supplies the premise.
   * `verify_solana_of_dig`: under `RuntimeSha256Value.digest H`, `verify_unobserved (dig H) ..` acceptance transfers to
     `verify_unobserved SolanaDigest.Insts.Aspis_coreDigestDigest32 ..` (the instance `stage2_owned` calls), by `AspisRefine.solana_instance_eq`.
   * `stage2_verify_step_of_completeness`: composition, `∃ s, Slice.index .. = ok s ∧ verify_unobserved SolanaDigest .. pub s () = ok (.Ok ())`.
3. `E2EDigestPin.lean`: `hostHashvIsOracle_unique`: two oracles satisfying `CpRows.HostHashvIsOracle` (equivalent to `DigestAgree HostSha256 (dig H) () ()`
   by `CpRows.digestAgree_hostSha256_dig_iff`) agree on every input of at most `Usize.max` bytes.

### 13.2 Why the probability idea does not give the joint satisfier

`DigestAgree` is the antecedent of the X1-verifies conclusion, and `RuntimeSha256Value.digest H` is a premise of every M-F1-6 step that
reads the verifier (`accRuntime`, `runContext19_rustVerdict_true`). Each pins `H` to the real hash; 13.1(3) proves the pin (unique on all realisable
inputs). A bound `P_H(exhausted) <= 33/10000` over ALL oracles gives some oracle on which the call publishes (13.1(1)), but not that the pinned
real-hash oracle `H0` is one of them: one point carries no mass. So the existence statement the idea asks for is relative to a named premise
`NotExhausted H0` (the emitted call on the real hash publishes). It is a concrete, checkable property of one run (and holds with probability at
least 0.9967 in the random-oracle idealisation), but it is not derivable from the bound. This is a change in the form of the claim, not in the target.

Two further obstructions to a joint instance, found while checking the premises:

* Two externals, one `H0`. `hd` is about `aspis_prover.host_hashv` (client side); `accRuntime` is about `solana_sha256_hasher.hashv`
  (on-chain). Both are opaque axioms; `CpRowsDigest.lean` already records that no SHA-256 model relates them. A joint instance needs
  `HostHashvIsOracle H0 ∧ RuntimeSha256Value.digest H0` for one `H0`: satisfiable in reality (both are SHA-256), not provable in the tree, not on an adoption list as a pair.
* The quantifier in `ExtractedAt`. `RunContext19 dc lc run c` has `ix`, `infos`, `returned` existentially bound, constrained only by
  `ConcreteVerifierAccepts` and `ix.data.slice.val = requestBytes.val`; nothing ties them to the CPI the Pool built. `ExtractedAt` then
  asks, for every such `c`, an extractor output (`Rspend`). At one fixed oracle this is a deterministic statement over all accepted
  inputs with that request data, including ones whose account bytes (checkpoint root, lane) differ from the run's. In the random-oracle
  idealisation a fixed `H` has accepting proofs for statements with no witness (about `2^446520` candidate proofs, soundness error about `2^-100` each),
  so I expect `ExtractedAt` at a fixed `H0` to be false for typical `H0`. This is an argument, not a Lean theorem (the opaque SDK rows prevent a formal
  refutation). The proofs in E2EAppendDischarge use `hExtract` only at the single context returned by `forward_run_context19`; the repair is to
  state the premise for that context (the `(ix, infos)` delivered by `terminal_verifier_accepts` from `hverify`) instead of `∀ c`. Not done here: it changes the
  premise of Headline 2's class predicate and needs your decision.

### 13.3 The bridge, exactly

Question: does the completeness statement (`verify_unobserved` on the proof bytes) connect to the `RunContext19` entry (`paymentOwnedEntry` on the seven-account snapshot)?

`stage2_owned` (7 accounts, request magic, `validate_asq8`, account 0 data of length `688 + proof_length`, statement validation, `PROOF_BYTES`, `semantic_public`,
`verify_unobserved SolanaDigest p s ()`, `emit_result`) shows the pieces. Status:

| Piece | Status |
| --- | --- |
| `s` = proof slice `[688, 56503)` of account 0 equals completeness `packed` | PROVED (`buffer_proof_slice`), premise: account-0 bytes `= preBytes ++ packed` |
| digest instance `SolanaDigest` vs `dig H` | PROVED (`verify_solana_of_dig`) under `RuntimeSha256Value.digest H` |
| `HostHashvIsOracle H0` and `RuntimeSha256Value.digest H0` for the same `H0` | NAMED (two opaque externals, 13.2) |
| `p = trPublic (publicOf32 c.payment c.compiled)`, i.e. `semantic_public val.statement = ok (trPublic ..)` for `val` from `validate_asq8` on the populated accounts | NAMED, not proved. `AspisBlitzRustNV5Entry` does this for the fixed `HonestSpend.Data` `nvEmittedPub d`; the completeness `c : CompiledPayment` is an arbitrary compiled payment, so a link `publicOf32 c.payment c.compiled = (nv public of d)` for a chosen `d` is needed |
| `validate_asq8` success on master, checkpoint, lane, registry, entry, tail accounts (PDA checks through opaque `create_program_address`/`to_bytes`) | NAMED; `nv_validate_asq8` proves it for the NV data under `ProgramIdsPositive`, `PubkeyEqPositive`, `PubkeyBytesPositiveOf`, `PubkeyPdaPositiveOf` |
| `paymentOwnedEntry (paymentCpiEntry dc lc infos) = ok (owned, current)` with `owned` the NV owned accounts | NAMED. Needs the `tryBorrowData`/`refDeref` rows at a concrete `cellBytes1`, the carrier row of `LANE-BYTES-SHARED.md` section 5 (not adopted) and the opaque `Clock::get` slot |
| `ConcreteVerifierAccepts`: `r1_pool_adapter.process` and `process_r1_cost_probe_instruction` on the same entry | NAMED; `concrete_of_execution` reduces it to the `process` equation plus byte visibility of the return data |
| Pool side: `PaymentRun19` with `HandlerSuccess19` and explicit `DataCells` for the eight CPI accounts (M-F1-3 withdrawal data) | NOT BUILT (the 12.2 joint (b)) |

The completeness theorem's verifier statement is therefore the right statement for the `verify_unobserved` call inside `stage2_owned`, and
that call is now connected (two rows above), but it is not yet connected to a `RunContext19` entry: the statement bridge and the account-snapshot
bridge are open. Consequence: the extractor side (`Rspend` for `parsePublic input.statement.pubBytes`) cannot come from the completeness run;
it needs an honest witness for that public (`HonestSpend`/`AspisHonestPublic` give one for the NV data), and the completeness `c` has to be
matched to that data.

### 13.4 Premise list of the relative satisfier that WOULD be needed (nothing below is a hypothesis of an exhibited theorem)

(1) the completeness hypotheses (the binder list of the adopted theorem), of which 29 adopted library rows, 12 allocation-success rows, `hwallet`, scope premises, and the 13 not-on-a-list rows of
`COMPLETENESS-ROWS.md` part two; (2) `NotExhausted H0` and `HostHashvIsOracle H0`; (3) `RuntimeSha256Value.digest H0`; (4) the adopted SDK rows
at concrete arguments (`PoolBorrowCarried`, `tryBorrowData`, `refDeref`, `poolAccountInfoClone`, the CPI frame rows, `invokeForReturnData`);
(5) the unadopted carrier row `∀ rc, cellBytes1 (dc rc) = cellBytes2 rc`; (6) the statement bridge and `validate_asq8` rows of 13.3; (7) the Pool-side
`PaymentRun19`; (8) the transaction-sequence premises of the Headline (`Transactions13`, `PreInitClean`, ...), untouched in this pass.
Joint satisfiability of (1) to (8) was not shown and no contradiction among them was found.

### 13.5 Probability statement, quantifier audit, HVZK

No new campaign bound. 13.1(1) is an existence statement from the existing `33/10000` bound; it is not a probability claim about `H0`, and 13.2 says why
it cannot become one. Quantifiers in the new theorems: `freshWallet_published_oracle_exists_*` binds `H` only in its two conjuncts, each tied to the same
`c, st, failure, pc`; `stage2_verify_step_of_completeness` is tied to one `acc`, `packed`, `pub`, `H`. HVZK: `E2EStage2VerifyBridge` imports
`AspisBlitzRustNV5Entry`, `AspisDigRuntime`, `CpLinkVerifyBridge`; `E2ECompletenessExists` imports `CpAlignFinalAdopted` and `R1AllAddressFiatShamir`;
`E2EDigestPin` imports `CpRowsDigest`. All must be rebuilt on the HVZK root before use there (completeness and `AspisX1` verifier text are in the
`copy_residual` hunk area only as in 10.6; not compiled).

### 13.6 Receipts

BUILD_HOST, root `OFFLOADS/codex-e2e-f16g-20261209` (objects of `codex-e2e-f16e-20261209` and the sealed pin read-only), one Lean process at a time,
own `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, `lean -j 1 -M 7000`. Host free disk 67 GiB. No cone, full or manifest replay.

| Module | LOC | Exit | Wall | Peak RSS KiB | Swap | SHA-256 |
| --- | ---: | :---: | ---: | ---: | :---: | --- |
| `E2ECompletenessExists` | 240 | 0 | 3.57 s | 6,485,316 | 0 | `db3344d42f955ca83c3a46af51d2e5d2c530f947b46a116f1c4f268de2f6a616` |
| `E2EStage2VerifyBridge` | 71 | 0 | 1.97 s | 4,928,496 | 0 | `079243e2fcc126e82ff608c921d00a361c77a6573c420900ac5d75a78c8c20b2` |
| `E2EDigestPin` | 50 | 0 | 2.66 s | 5,728,328 | 0 | `c2ec1d375d1c64a304a092e1410c09375f3177eb750abe2282032e7c60c84e78` |

Failed compiles on the way (not rerun unchanged): `E2ECompletenessExists` exit 1 (unknown `FS2.lazyMean_const`, the lemma is `FS.lazyMean_const`;
`push_neg` deprecation); `E2EDigestPin` exit 1 (`Array.from` unfolded through a `cast`; replaced by `Aeneas.Std.Array.from_val`). The first compile of
`E2ECompletenessExists` used a `lean` process at 6.49 GB RSS, above `MemoryHigh` and below `MemoryMax`; no swap.

`#print axioms`: `exists_oracle_not_of_lazyMean_lt_one`: `propext`, `Classical.choice`, `Quot.sound`. `buffer_proof_slice`: the same three.
`hostHashvIsOracle_unique`: the three plus `aspis_prover.host_hashv`. `verify_solana_of_dig`, `stage2_verify_step_of_completeness`: the three plus the frozen
opaque stubs `solana_hash.Hash`, `solana_sha256_hasher.hashv`, `solana_hash.Hash.to_bytes`, `AspisX1.alloc.collections.TryReserveError`,
`AspisX1.BoxArray...try_from`, `AspisX1.alloc.vec.Vec.into_boxed_slice`, `AspisX1.alloc.vec.Vec.try_reserve_exact`, `AspisX1...Iterator.any.default`.
`freshWallet_published_oracle_exists_{transfer,withdrawal}`: the three plus the opaque constants that `CPQUICK-AXIOMS.json` lists for the adopted theorem
(`aspis_prover.host_hashv`, `solana_pubkey.Pubkey`, the zeroize, `getrandom_1`, `Vec`, `core.slice` and `core.num` stubs); no new one. `sorryAx`, `ofReduceBool`,
`native_decide`: absent.

### 13.7 Remaining

1. Owner decision: restate `ExtractedAt` at the Pool's actual verifier context (13.2, last item), and the carrier row (`LANE-BYTES-SHARED.md` section 5).
2. A named premise `NotExhausted H0 ∧ HostHashvIsOracle H0 ∧ RuntimeSha256Value.digest H0` as the statement of "the real hash is a typical oracle", if the joint instance is still wanted.
3. The statement bridge (13.3 row 3) and `validate_asq8`/account-snapshot bridges to a populated seven-account entry; then the Pool-side `PaymentRun19` join.

## Eighth pass (e2ef16h)

Target: restate the extraction premise of `TerminalRootAcceptanceSupport` so that it applies only to the verifier context that
`forward_run_context19` builds from the root's own forward run; tie it to the M-F1-3 event "not `rustFails`"; prove the old
premise implies the new one; record whether the old premise is unsatisfiable. Current 9 Dec pin only.

**Verdict: `RESTATED=YES`, `PROB=NAMED-MISMATCH` (the probability corollary is proved for an aligned campaign; the alignment is
a named premise, not derived from the M-F1-6 sequence, see 14.3), `OLD-UNSAT=ARGUED` (not a Lean theorem; an idealised-model lemma
is proved, see 14.4).** No joint satisfier of the whole premise set is claimed.

### 14.1 Before / after (verbatim definitions)

Before (`E2ETerminalRootAcceptance.lean`):

```lean
def ExtractedAt (dc : DataCells) (lc : LamportCells) (run : PaymentRun19) : Prop :=
  ∀ c : EntryContext, RunContext19 dc lc run c →
    ∃ (input : Input) (decoded : R0P.Public AspisV8R15.ExactTowerBase.M31Exact) (w : Wspend),
      EntryImage c input ∧ SemanticPublicWire.parsePublic input.statement.pubBytes = some decoded ∧
      Rspend decoded w
-- TerminalRootAcceptanceSupport dc lc pool env (.call ix infos ..) :=
--   ix.program_id = pool → ∀ clock rent, env.clock = .ok (.Ok clock) → env.rent = .ok (.Ok rent) →
--     ExtractedAt dc lc ⟨pool, infos, ix.data.slice, clock.slot, rent, (), ()⟩ ∧ SharedAt dc lc ⟨...⟩
```

After (`E2EExtractionRestated.lean`):

```lean
def ExtractedCtx (c : EntryContext) : Prop :=          -- the body of ExtractedAt, one context
  ∃ input decoded w, EntryImage c input ∧ parsePublic input.statement.pubBytes = some decoded ∧ Rspend decoded w
def forwardContext19 .. hload hver : EntryContext :=   -- Classical.choose of forward_run_context19's existential
  Classical.choose (forward_run_context19 dc lc response boundary eqContract pool infos idata slot rent
    inputs layout verified host1 l1 l2 hload hver)
-- TerminalRootAcceptanceSupportF dc lc response boundary eqContract pool env (.call ix infos ..) :=
--   ix.program_id = pool → ∀ clock rent inputs layout verified host1 l1 l2
--     (hload : load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs))
--     (hver : verifyTrace pool infos inputs layout clock.slot () l1 = .ok ((.Ok verified, host1), l2)),
--     env.clock = .ok (.Ok clock) → env.rent = .ok (.Ok rent) →
--     ExtractedCtx (forwardContext19 .. hload hver) ∧ SharedCtx ⟨pool, infos, ix.data.slice, ..⟩ (forwardContext19 .. hload hver)
```

Changes of quantifier and carrier. The quantifier `∀ c, RunContext19 .. c →` is gone; the premise is about one context per root, the one
`forward_run_context19` returns for that root's `hload` and `hver` (the same hypotheses as `TerminalRootAppendSound`; `prepareTrace` and the master-bytes
guard are not needed to build the context and are not repeated, which makes the premise no stronger). `SharedAt` had the same over-quantification and is restated the same way
(`SharedCtx`). Three new binders on the support predicate (`response`, `boundary`, `eqContract`), all already binders of the
Headline 2 theorem (`accResp`, `accBoundary`, `eqRow`). `forwardContext19` is a choice from an existential: the premise names the context
the forward adapter proves to exist, with `forwardContext19_spec` giving its `RunContext19`, `stage2_owned` and result-decode facts. If the adapter's
existential has several witnesses the choice picks one; the proofs use only the spec, so any witness would do.

Theorems (all compiled, 14.5): `supportF_of_support` (old support implies new support, so nothing used by the old premise is lost; the converse is not claimed),
`terminalAppendVerified_of_forward_run_acceptanceF` (the fifth-pass composite with `hExtract`/`hshared` replaced by the context-local premises; the proof body is the old one with `c` taken from
`forwardContext19_spec`), `terminalRootAppendSound_of_acceptanceF`, and `checkpoint_tree_sequence_invariant_acceptance_restated`
(`E2EHeadline2Restated.lean`: the statement of `checkpoint_tree_sequence_invariant_acceptance` with the class predicate replaced, all other binders and the conclusion identical;
`#print axioms` count 89, the same as the old theorem).

### 14.2 The extraction premise is the M-F1-3 event

`E2EExtractionCampaign.extractedCtx_of_not_rustFails`: given a campaign run list `runs`, coins with `¬ rustFails D d runs coins`, and an aligned context `c`
(`TerminalCampaignAligned H cs runs`: `∃ r ∈ runs, r.context = c ∧ rustVerdict H c = true`), and `r.reply = rustVerdict H r.context` for the shadow runs, `ExtractedCtx c`.
Proof: `AspisE2E.Verifier.not_rustFails_extracts_valid` (the M-F1-3 lemma, imported unchanged from `E2EVerifierSoundness`) gives `decoded`, `w`, `Rspend decoded w` at `callerImage d c`;
`callerFilter c = false` follows from the verdict (`callerFilter_verdict_false`), and `callerImage_spec` gives `EntryImage c (callerImage d c)`.
No second event: the failure event of the restated premise is a subset of `rustFails`.

Probability (`terminal_extraction_except_prob`, `..._with_kappa`): for `ctxs : (Bytes → State) → List EntryContext` with `∀ H, TerminalCampaignAligned H (ctxs H) (campaignRuns D d adv k H)`,
`extractionFailureMass D d adv k ctxs g ≤ rustCampaignMass D d adv k g` (same `mean` over the `embDomainF callerFilter2` oracle space and the extractor coins as `e2eNativeDebitsFailureMass`),
hence for every `Q`, `1 ≤ k`, `ownReads ≤ Q`: `≤ (Q + k) / 2^100` (via `rust_campaign_soundness_strict_d4`) and `≤ (Q + k) / 2^100 + kappa (Q + 1111 k)` (via
`rust_campaign_soundness_final`; `kappa (Q + 1111 k) ≤ 6 (Q + 1111 k)^2 / 2^256` as in M-F1-3). The contract hypotheses are `ContractAny` and `ContractReserve` only, as for `native_debits_backed_unaided`.
Consequence: except with that probability, every context in `ctxs H` satisfies `ExtractedCtx`, so the extraction half of `TerminalRootAcceptanceSupportF` holds at every terminal whose
forward context is in `ctxs H` (`extractedCtx_forward_of_not_bad`). The bound is the M-F1-3 bound unchanged; nothing is added or double counted.

### 14.3 Exact mismatch between the M-F1-3 campaign and the M-F1-6 sequence (why `PROB=NAMED-MISMATCH`)

1. Alignment is a premise, not a consequence. In M-F1-3 the corresponding premise is `NativeCampaignAligned` (the `i`-th vault-touching transaction's verifier call IS the adversary's `i`-th submission under one `H`,
   a modelling choice of the experiment that its record already names). M-F1-6 has no such statement: its sequence is `Transactions13` with roots `Execution21` and a verifier context `forwardContext19` built from the real Pool host
   `SolanaPairForestTerminalHostV1` whose `invoke_for_return_data_v1` is a single opaque constant, not indexed by `H`. `TerminalCampaignAligned` states the missing identification: `forwardContext19 .. = r.context` for some campaign submission `r`, with the
   verdict true at `H`. Deriving it needs the host-parametric form of `verifyTrace` for the M-F1-6 terminals (the Native SOL path of M-F1-3 uses `process_pair_forest_terminal_with_host_v1` with `oracleTerminalHost dc lc H`;
   the `SplHostParametricity` pool half exists on the M-F1-3 branch and was not ported here) plus `oracleVerifier_eq_stage2_owned_at_Hreal` at the real oracle. Not done.
2. One oracle versus a family. The Headline fixes the real oracle (`accH` with `RuntimeSha256Value.digest accH`); the M-F1-3 bound is a mass over uniform `H`. The corollary is a statement about the family `ctxs H`, as `hAligned : ∀ H, ...` is in M-F1-3; transferring it to the single real `accH` is the random-oracle idealisation, not a theorem about SHA-256.
3. Unaided adversary only. M-F1-3 has no honest users' proofs. A terminal whose verifier call carries an honest user's proof is not a submission of the unaided adversary; its extraction premise has to come from completeness or from the redirect game (F2), not from this corollary.
4. Count. Every aligned terminal needs its own submission, so `k` must be at least the number of committed terminals considered, and `Q` is the adversary's own hash reads for the whole campaign.
5. `SharedCtx` (Pool lane-account bytes equal the verifier's lane snapshot bytes; the unadopted carrier row of `LANE-BYTES-SHARED.md`) is not a probabilistic event and is not covered by the corollary. It stays a separate premise.

### 14.4 The old premise at a fixed oracle (`OLD-UNSAT=ARGUED`)

Exact (no model): `not_extractedAt_of_bad_ctx`: one `RunContext19` context without extractor output refutes `ExtractedAt`.

Argument, not a Lean theorem. `RunContext19 dc lc run c` leaves `ix`, `infos`, `returned` existentially bound; `c` is any context accepted by `stage2_owned` on the seven-account snapshot with request bytes of this run. So `ExtractedAt` at the fixed real oracle says
that NO accepted proof exists on any such snapshot whose public statement lacks a witness. Soundness at `2^-100` bounds the acceptance probability of a witness-free statement per candidate; it does not say that none of the `~2^446520` candidate proofs of 55,815 bytes is accepted by one
fixed oracle. In an idealised model (this is the model, not the verifier): `M = 2^a` well-formed candidates, each accepted independently with probability `2^-b` at a uniform oracle, `b <= a`. Then the probability that none is accepted is at most `2^-(a-b)`
(`E2EOldPremiseIdealised.idealised_no_false_accept_le`, instance `idealised_instance`: `a = 446520`, `b = 100`, bound `2^-446420`, kept symbolic, no numeral evaluated). Hence under the model `ExtractedAt` fails at all but a `2^-446420` fraction of oracles.
Model assumptions not proved: acceptance probability of a candidate is at least `2^-b` (soundness gives only an upper bound), independence, the count of well-formed candidates, and that the real hash behaves as a typical oracle. A formal unsatisfiability proof is blocked by the opaque SDK rows
(no model of `stage2_owned` acceptance on arbitrary snapshots). The restated premise avoids the issue: it names one context, fixed by the root's own execution.

### 14.5 Receipts

BUILD_HOST, root `OFFLOADS/codex-e2e-f16h-20261209` (objects of `codex-e2e-f16g/e/d/c-20261209` and the sealed pin read-only), one Lean process at a time, each in its own
`systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0 -p TasksMax=256`, `lean -j 1 -M 7000`. No cone, full or manifest replay. Source revision base `329d64ed492` plus the four new files.

| Module | LOC | Exit | Wall | Peak RSS KiB | Swap | SHA-256 |
| --- | ---: | :---: | ---: | ---: | :---: | --- |
| `E2EExtractionRestated` | 232 | 0 | 2.93 s | 5,189,228 | 0 | `88ada03ddee296726148b4f1ceaa2758d8c04fe7418ab17e1f99e67d7f18a1a8` |
| `E2EOldPremiseIdealised` | 80 | 0 | 2.94 s | 5,204,564 | 0 | `c07d5196d4e406e07ce68ccd3fc7ed3bd0fd929cc96825f1560f4f3f51942caf` |
| `E2EExtractionCampaign` | 174 | 0 | 2.99 s | 5,192,264 | 0 | `919e16e82560a0fc435675172d6345d5d8a7cc39a35ad8ccf380c62eb08b3f88` |
| `E2EHeadline2Restated` | 176 | 0 | 2.98 s | 5,188,456 | 0 | `a823518a3a9b0ec1b979b6bd27bd0f12e0464804ab60de353a7b0a27ad1b5043` |

Failed compiles on the way (not rerun unchanged): `E2EExtractionRestated` exit 1 twice (unknown `terminalAppendVerified_of_appendOK_and_links`, then `frontierAt`: namespaces `AspisE2E.TerminalAppendRun`, `AspisRefine.Payment.Codecs` were not opened);
`E2EOldPremiseIdealised` exit 1 twice (unknown `EntryContext`: namespace `AspisRefine.Stage2` not opened). Each fixed in source before the next compile.

`#print axioms` (counts of axioms listed; the three standard ones plus frozen opaque stubs, no `sorryAx`, no `ofReduceBool`, no `native_decide`):
`supportF_of_support` 53, `terminalAppendVerified_of_forward_run_acceptanceF` 53, `terminalRootAppendSound_of_acceptanceF` 78,
`checkpoint_tree_sequence_invariant_acceptance_restated` 89 (old `checkpoint_tree_sequence_invariant_acceptance`: 89), `extractedCtx_of_not_rustFails`,
`extraction_failure_le_rustCampaignMass`, `terminal_extraction_except_prob`, `terminal_extraction_except_prob_with_kappa` 19 each (the M-F1-3 set), `not_extractedAt_of_bad_ctx` 53,
`idealised_no_false_accept_le` and `idealised_instance`: `propext`, `Classical.choice`, `Quot.sound` only.

HVZK: the four modules import `E2ETerminalRootAcceptance`, `E2ENativeDebitsJoin`, `E2EHeadline2Acceptance` and their closures; they must be rebuilt on the HVZK root before use there (not compiled).

### 14.6 Remaining

1. Derive `TerminalCampaignAligned` for the M-F1-6 terminals (host-parametric `verifyTrace`, 14.3 item 1), or adopt it as the named experiment premise as M-F1-3 does.
2. Honest-proof terminals: extraction premise from completeness or F2 (14.3 item 3).
3. The carrier row for `SharedCtx`, the statement and account-snapshot bridges of 13.3, `NotExhausted H0` (13.7), unchanged.

## HVZK re-check (10 December 2026)

TARGET: HVZK pin `codex/hvzk-pin-20261209` (`e8b9f0a16db`), merged into `M-F1-6`'s base (clean merge, no conflicts, no edits to any merged file). Branch: `codex/e2e-f16-hvzk-20261210`.
Build host: BUILD_USER@BUILD_HOST. Object root: OFFLOADS/e2e-hvzk-recheck-20261210/objects-f16 placed first, then the complete HVZK cone root (OFFLOADS/hvzk2-20261209/cone-root/objects and the library roots of its `paths.txt`); no pnland root in the path. The E2E modules are flat top-level modules absent from the cone root, so no top-level-directory shadowing arose and no cone object was rebuilt or linked. One Lean compile at a time, each in its own `systemd-run --user --scope` (MemoryHigh=6G, MemoryMax=8G, MemorySwapMax=0, TasksMax=256), `lean -j 1 -M 7000 -DElab.async=false`, Lean 4.36.0-rc2. No cone, full or manifest replay; no module was compiled twice. Host free disk stayed above the 60 GiB floor.

RESULT: every module compiled on the first attempt, exit 0, swap 0, peak RSS below 6.6 GB. **Zero repairs: no source file of this branch changed.** The source SHA-256 prefixes below equal those of the pre-HVZK receipts. No imported verifier theorem used by these modules was renamed or retired (the 42 removed declarations of HVZK-PIN-STEP2.md section 3 are prover and completeness declarations that no module of this branch imports). The headline statements are unchanged.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `PoolCombinedNative32` | 0 | 5.22 | 4,818,588 | 0 | `37aab21346da` |
| `PoolDispatchAndInit6` | 0 | 2.89 | 4,934,812 | 0 | `654d188fc80c` |
| `PoolInvocationEnv7` | 0 | 5.83 | 5,029,224 | 0 | `c4429324c7cc` |
| `PoolNativeLamportBounds32` | 0 | 2.95 | 4,782,504 | 0 | `c1de2903354c` |
| `E2ELaneCodecBridge` | 0 | 5.87 | 4,617,188 | 0 | `e6f73936aa17` |
| `E2ERequestCodecBridge` | 0 | 7.54 | 4,556,900 | 0 | `ecb7fd24d42b` |
| `E2EVerifierSoundness` | 0 | 4.20 | 4,940,712 | 0 | `771d81ef9d6c` |
| `E2ESplCustodyBridge` | 0 | 2.51 | 5,198,656 | 0 | `9d3fe1bc6cde` |
| `E2EMerkleForestModel` | 0 | 3.44 | 1,966,492 | 0 | `f4c72fe3e611` |
| `E2EForestCarriedBorrow` | 0 | 18.54 | 5,333,840 | 0 | `88734a0af2cc` |
| `E2EPoolDispatch32` | 0 | 9.21 | 5,157,020 | 0 | `edc376308750` |
| `E2ECheckpointRootInvariant` | 0 | 29.87 | 5,407,604 | 0 | `fac9712f6bdd` |
| `E2ELeafTreeCore` | 0 | 23.43 | 5,247,432 | 0 | `ef4ec4e7c482` |
| `E2EPoseidonCompressBridge` | 0 | 21.79 | 5,476,636 | 0 | `f0997bcd9445` |
| `E2ETransitionLoopShape` | 0 | 3.26 | 5,005,036 | 0 | `36d488d83086` |
| `E2ETerminalAppendBridge` | 0 | 2.91 | 5,218,812 | 0 | `80285bc0fd1e` |
| `E2ETerminalAppendRun` | 0 | 2.29 | 5,227,016 | 0 | `18f687fdeacd` |
| `E2EForwardAdapter` | 0 | 2.67 | 5,248,208 | 0 | `aea96a0bd6e0` |
| `E2EAppendDischarge` | 0 | 2.87 | 5,250,512 | 0 | `374890a4fdd8` |
| `E2ENativeDebitsJoin` | 0 | 2.78 | 5,236,572 | 0 | `c125f4e66810` |
| `E2EAudit` | 0 | 2.18 | 5,191,580 | 0 | `9d6cead80bc7` |
| `E2ECompletenessExists` | 0 | 2.97 | 6,576,352 | 0 | `db3344d42f95` |
| `E2EDigestPin` | 0 | 2.25 | 5,801,056 | 0 | `c2ec1d375d1c` |
| `E2ELeafProvenanceInvariant` | 0 | 47.97 | 6,148,120 | 0 | `a8023e774a9a` |
| `E2ETerminalRootAcceptance` | 0 | 1.98 | 5,222,356 | 0 | `aed2a824c54b` |
| `E2EExtractionRestated` | 0 | 2.18 | 5,231,344 | 0 | `88ada03ddee2` |
| `E2EExtractionCampaign` | 0 | 2.09 | 5,231,552 | 0 | `919e16e82560` |
| `E2EF16NonVacuityAudit` | 0 | 4.50 | 5,032,168 | 0 | `59c15cd84aef` |
| `E2EHeadline2Acceptance` | 0 | 2.05 | 5,230,232 | 0 | `3a324f5184be` |
| `E2EHeadline2Restated` | 0 | 2.05 | 5,230,264 | 0 | `a823518a3a9b` |
| `E2ELaneBytesCarried` | 0 | 1.65 | 4,454,192 | 0 | `3666f815487a` |
| `E2EOldPremiseIdealised` | 0 | 2.23 | 5,238,452 | 0 | `c07d5196d4e4` |
| `E2EStage2VerifyBridge` | 0 | 1.83 | 4,946,528 | 0 | `079243e2fcc1` |
| `E2ETerminalAppendNonVacuity` | 0 | 1.85 | 5,203,972 | 0 | `8f8b814dbfcb` |

Order: first the four Pool-side modules of `proofs/sequence-invariants` that this branch adds and the HVZK cone root does not contain (`PoolCombinedNative32`, `PoolDispatchAndInit6`, `PoolInvocationEnv7`, `PoolNativeLamportBounds32`; they import only cone modules, `AspisX2`-side), then the 30 `proofs/end-to-end` modules in dependency order. The lists of 10.6, 11.6, 12.3, 13.5 and 14 (recompile on HVZK) are covered completely; the 13.x modules (`E2EStage2VerifyBridge`, `E2EDigestPin`, `E2ECompletenessExists`, `E2ELaneBytesCarried`) and the eighth pass (`E2EExtractionRestated`, `E2EExtractionCampaign`, `E2EHeadline2Restated`, `E2EOldPremiseIdealised`) are included. Of the old-versus-new text: `E2EVerifierSoundness`, `E2ERequestCodecBridge`, `E2ESplCustodyBridge`, `E2ENativeDebitsJoin`, `E2EAudit` of this branch differ from the M-F1-3 versions and were compiled from this branch's text (separate object root from the M-F1-3 re-check).

`#print axioms` (174 audited statements over all modules): no `sorryAx`, no `Lean.ofReduceBool`, no `Lean.trustCompiler`, no new axiom. Counts compared with the pre-HVZK records: `supportF_of_support` 53, `terminalAppendVerified_of_forward_run_acceptanceF` 53, `terminalRootAppendSound_of_acceptanceF` 78, `checkpoint_tree_sequence_invariant_acceptance_restated` 89 and the unrestated `checkpoint_tree_sequence_invariant_acceptance` 89, `extractedCtx_of_not_rustFails`, `extraction_failure_le_rustCampaignMass`, `terminal_extraction_except_prob(_with_kappa)` 19 each, `not_extractedAt_of_bad_ctx` 53, `runContext19_verifier_append` and `runContext19_terminalAppendVerified_modulo_links` 53, `idealised_*` and `buffer_proof_slice` and the `E2ETerminalAppendBridge` theorems standard only (3), `exists_oracle_not_of_lazyMean_lt_one` 3. All equal the pre-HVZK counts recorded in sections 10.7, 11.7, 13.6 and 14.5; the full per-theorem list is in the logs. Only counts (not the axiom name sets) were compared, as the old logs are no longer on the host.

Headline status: the extraction premise, Headline 1a/1b/2 and the restated Headline 2 statements are textually unchanged and now check against the HVZK `AspisX1`. The conditional parts (named premises, relative non-vacuity, joint satisfier not exhibited) are exactly as before; this re-check adds no discharge.

Logs: OFFLOADS/e2e-hvzk-recheck-20261210/logs/f16-*.log; receipts receipts-f16.tsv in the same directory.
