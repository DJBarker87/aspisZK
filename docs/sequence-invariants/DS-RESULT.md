TARGET LINE: release on main 61abe449c8f (selection build/proofs/selection/SELECTION-RELEASE-20261208.tsv, 9,881 modules, one environment); the Pool program's translation AspisX2 as selected there; custody lane ("fund-v3"); adopted rows on main + `CandidateRuntimePoolOwnerWrite` (adopted 8 Dec ~21:04 UTC / 21:10 UTC) + `RuntimePoolNestedOutcome15` (adopted 9 Dec 2026) + `RuntimePoolNestedOutcome15At7` (adopted 9 Dec 2026) + `RuntimeFaithfulPool33` (adopted 9 Dec 2026 with conditions, discharged in Pass 8); NO frozen selection files modified.

## Ninth pass (gm-dsinv9)
- **VERDICT**: **MULTIMASTER=PROVED, NONVACUOUS=RELATIVE** (the witness takes two successful real entrypoint runs as hypotheses, like passes 5-8; no concrete run is exhibited).
- **Scope change**: both headlines (`pool_sequence_no_double_spend`, `same_tx_double_spend_aborts`, `proofs/sequence-invariants/PoolDoubleSpendSeq4.lean`) now cover sequences touching ANY number of masters (SPL Token and native SOL, any order, several roots per transaction). The single-master scope of pass 8 (`hMaster` inside `PoolRootEntrypoint7`, `master` parameter of `TxClassDS4`) is removed from the headlines. The pass-8 statements remain as corollaries `pool_sequence_no_double_spend_single_master` and `same_tx_double_spend_aborts_single_master`.

### Before / after (statements)
- **Before (pass 8)**: for `master : Pubkey` fixed, `(hClasses : ∀ t ∈ ts, TxClassDS4 pool master ...)` (each terminal Pool root has `accounts[0].key = master`) gives `(committedNullifiers pool ts).Nodup`, `SpentOccupied (Occupied pool) (markerKey pool master) (committedNullifiers pool ts) after`, and the verifier-codec link; `same_tx_double_spend_aborts`: `TxClassDS4 pool master ...` and `¬ (txNullifiers pool t).Nodup` give `t.1.committed = false` and `OccupiedMarker` preserved.
- **After (pass 9)**: `(hClasses : ∀ t ∈ ts, TxClassDS8 pool ...)` (no `master`, no `hMaster`; `TxClassDS8`/`RootClassDS8`/`PoolRootEntrypoint8` are the pass-8 classes with only that hypothesis and parameter deleted) gives
  `∀ m, (committedNullifiersForMaster pool m ts).Nodup ∧ SpentOccupied (Occupied pool) (markerKey pool m) (committedNullifiersForMaster pool m ts) after ∧ (verifier-codec link for each listed nullifier, with a witnessing committed root whose accounts[0].key = m)`, and
  `(committedMasterNullifiers pool ts).Nodup ∧ ∀ p ∈ committedMasterNullifiers pool ts, Occupied pool after (markerKey pool p.1 p.2)`.
  `same_tx_double_spend_aborts`: `TxClassDS8 ...` and `∃ m, ¬ (txNullifiersForMaster pool m t).Nodup` give `t.1.committed = false` and `OccupiedMarker` preserved at every key.
- **What "double spend" means across masters**: a double spend under master `m` is a repeat of a nullifier within `committedNullifiersForMaster pool m ts` (equivalently a repeated pair `(m, n)` in `committedMasterNullifiers`). The marker address is `markerKey pool m n`, a function of the master key (nullifier.rs:146-158). The same nullifier `n` under two different masters is two different markers and is NOT excluded by these theorems.
- **Carrier changes**: `rootNullifier` (nullifier only) is joined by `rootMasterNullifier` (pair `(accounts[0].key, nullifier)`, chosen with the same `Classical.choose` pattern) and the projection `rootNullifierForMaster pool m`. The new `committedNullifiersForMaster pool m ts` is the filter of the pair list by `m`; `committedNullifiersForMaster_eq_proj` proves this. The single-master equalities `committedNullifiers_single_master_eq` connect old and new lists when every terminal root addresses `master`.

### How it is proved (projection, no address premise)
- `pool_root_entrypoint8_preserves_occupied_marker`: every top-level Pool root (all four handlers, SPL and native) preserves `OccupiedMarker pool` at EVERY key `k`, for any `accounts[0]`. This is the pass-8 per-handler theorems with `master` never used. A root of another master `m' ≠ m` therefore cannot clear a marker of `m`, and contributes `none` to `rootNullifierForMaster pool m` (`rootNullifierForMaster_none_of_other_master`). The root belonging to `m` satisfies `PoolRootEntrypoint7 pool m` (`PoolRootEntrypoint8.toSingleMaster`). So the projected sequence meets the single-master premises with nothing assumed about addresses.
- **No SHA-256/PDA injectivity row is used by the headlines.** The per-master frame lemma asked for in the brief (roots of other masters leave master `m`'s lanes, root pages and marker namespace unchanged) is NOT proved and is not needed for these headlines. An earlier draft of `PoolMultiMasterFrame9.lean` attempted it for all four handlers; it did not compile and that section was removed. Gap, recorded: no full-state per-master frame theorem exists.

### Cross-master note binding (Task 2), supplementary (`PoolMultiMasterFrame9.lean`)
- Proved from `AspisX2`: `load_terminal_inputs_binds_master_and_asset` (a valid terminal root has `request.public.pool = accounts[0].key`, `request.public.asset_id = master.identity.asset_id`, `checkpoint.master = accounts[0].key`); address disjointness across distinct masters for markers, lanes, checkpoints, root pages and masters (`marker_address_ne_of_distinct_masters`, ..., `master_namespace_disjoint_of_distinct_masters`), parameterized by the structure `SdkAddressDerivationInjective` (SHA-256 / PDA injectivity and `create_program_address` vs `create_with_seed` separation; the adopted `SdkAddressDerivation` row, to be checked against that row's exact text before it is cited as adopted).
- `no_cross_master_note_double_spend` (one note commitment cannot be spent under two masters) holds only under three named premises, none proved here: `VerifierAssetBindingPremise` (verifier acceptance binds the opened note's asset to `public.asset_id`; cross-program, depends on the verifier AIR and `PoolVerifierCodecBridge`), `NoteCommitmentAssetBinding` (Poseidon2 commitment binding), and `DistinctMastersDistinctAssetIds`. The third is a deployment discipline: `pair_forest.rs` makes the master PDA depend on `asset_mint`, but the Rust source does not check that `asset_id` values are unique across mints. Treat it as an OPEN premise, not a fact.

### Non-vacuity (Task 3)
- `two_master_sequence_nonvacuous` and `two_master_sequence_instantiated` (`PoolDoubleSpendNonVacuity5.lean`): `ts = [t1, t2]` (length 2, both committed, one terminal spend each), run 1 against an SPL master `m1` (prepare plan `.Spl`), run 2 against a native-SOL master `m2 ≠ m1` (plan `.Native`), `committedMasterNullifiers pool ts = [(m1,n1),(m2,n2)]`, `TxClassDS8` for both transactions, every other hypothesis of the headline discharged, and the headline instantiated.
- Hypotheses of the witness (not of the headline): the two real runs `processor.process_instruction pool infosᵢ dataᵢ = .ok (.Ok ())`; pre-allocated marker branch (`created = none`) for both; `hDisj` (the two runs' account keys pairwise distinct); `hFrame` (the logged effects of run 1, folded by the concrete post-state functions, leave run 2's account keys unchanged). The two `hSpl1`/`hNative2` labels select the SPL and native shapes. Hence RELATIVE, not unconditional. The witness uses the frozen 0-argument `process_instruction`, so its axiom list carries `Clock.get`/`runtime_stack_height_v1` (as the pass 5-6 witnesses do); the headlines do not.

### Quantifier audit
- `hClasses` quantifies over `t ∈ ts`, with `ts` tied to the forward run `Transactions13 ts before after`; roots inside are the committed instruction lists of those transactions. `PoolRootEntrypoint8` carries per-root `env`, `hProc`, `hFaith`, `EntryData`/`EntryLamports`; none quantifies over a record unrelated to the run. The `∀ m` in the conclusion ranges over `Pubkey`, with the non-empty content tied to roots found in `ts` by `rootMasterNullifier`; for an `m` that no root addresses the list is empty and the statement is trivially true.
- `rootMasterNullifier` selects `(mAcc, inputs, n)` with `Classical.choose`; uniqueness is proved (`rootMasterNullifier_of_call`: the choice equals the given witness because `index_usize` and `load_terminal_inputs_v1` are functions).
- `PoolRootEntrypoint8` is `PoolRootEntrypoint7` minus `hMaster`. `hMaster` was an assumption restricting the class; removing it widens the class, so the pass-8 theorem is a corollary of the new one (`PoolRootEntrypoint7.toMultiMaster`, `TxClassDS4.toMultiMaster`). Premises still open: `hProc` (entrypoint outcome agreement) and `hCodecBridge` (verifier-codec agreement, proved on `archive wip/e2e`, not on main).

### Compile receipts (build host, one compile at a time, `lean -j1 -M7000`, scope `MemoryHigh=6G MemoryMax=8G MemorySwapMax=0`, `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2`, base `7f7ddd1594d` plus the pass-9 working tree, objects of passes 6-8 reused; no cone, full or manifest replay)
| Module | Exit | Wall | Peak RSS | Swap | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `PoolDoubleSpendSeq4` | 0 | 8.27s | 5,000,808 KiB | 0 | `c7ff02a47844` |
| `PoolDoubleSpendNonVacuity5` | 0 | 9.53s | 5,021,832 KiB | 0 | `8a639b91d6f7` |
| `PoolMultiMasterFrame9` | 0 | 11.97s | 5,000,700 KiB | 0 | `47fc6f12a499` |
- `#print axioms` (zero `sorryAx`, zero `ofReduceBool`, zero new axioms; extra names are the frozen `AspisX2` opaques): `pool_sequence_no_double_spend` std 3 + 75; `same_tx_double_spend_aborts` std 3 + 74; `same_tx_master_double_spend_aborts` 3 + 74; `pool_sequence_no_double_spend_single_master` 3 + 75; `same_tx_double_spend_aborts_single_master` 3 + 74; `pool_root_entrypoint8_preserves_occupied_marker` 3 + 74; neither `runtime_stack_height_v1` nor `Clock.get` appears in any of them. `two_master_sequence_nonvacuous` 3 + 76 and `two_master_sequence_instantiated` 3 + 77 (include the frozen `process_instruction` constants). `PoolMultiMasterFrame9` theorems: 3 + 6 to 11.
- Pass-8 `_instantiated` witnesses in `PoolDoubleSpendNonVacuity5.lean` were re-pointed to the `_single_master` corollaries (four call sites); no other change to them.
- `PoolInvocationEnv7` was not recompiled (unchanged). Zero files in `SELECTION-RELEASE-20261208.tsv` modified.

---

## Eighth pass (gm-dsinv8)
- **VERDICT**: **OKLEMMA=PROVED, GATE=PASS, MASTER=SCOPED (single-master sequences only)**.
- **Scope of both headlines (`pool_sequence_no_double_spend`, `same_tx_double_spend_aborts`)**: **single-master sequences only** (see Condition 3 below).

### Owner Adoption Record (9 Dec 2026)
- **Verbatim adoption text (`AspisContracts.RuntimeFaithfulPool33`, `proofs/sequence-invariants/PoolInvocationEnv7.lean:441`)**:
  > RuntimeFaithfulPool33 (adopted 9 Dec 2026 with conditions): for a successful top-level Pool invocation, on which every logged write and lamport transfer answered Ok (lemma AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok), the accounts afterwards equal the in-order fold of the logged CPIs, data writes and direct lamport transfers from the accounts before; nothing else changes any account. The non-vacuity theorems show the hypotheses are consistent; that real Solana satisfies this row is what the adoption asserts.
- **`AspisContracts.RuntimePoolNestedOutcome15At7` (`proofs/sequence-invariants/PoolInvocationEnv7.lean:460`)**: **adopted 9 Dec 2026** (per-invocation generalization of `AspisContracts.RuntimePoolNestedOutcome15`, reducing to it definitionally by `rfl` at `frozenSyscalls7` via `RuntimePoolNestedOutcome15At7_frozen`).

### Condition 1 — Logged Write & Lamport-Transfer `Ok` Lemma (`OKLEMMA=PROVED`)
- Proved **`AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok`** (`proofs/sequence-invariants/PoolInvocationEnv7.lean:2012`) and its frozen-environment specialization **`AspisRefine.Pool.InvocationEnv7.processTrace32_logged_writes_and_transfers_ok`** (`:2056`, 1-line corollary at `frozenSyscalls7` via `processTraceAt7_frozen = rfl`):
  - Whenever `processTraceAt7 env program accounts data [] = .ok (.Ok (), log)` (and likewise `processTrace32 program accounts data [] = .ok (.Ok (), log)`):
    1. For every `Entry32.WRITE account start stop bytes answer ∈ log`, `answer = .Ok () ∧ account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())`.
    2. For every `Entry32.TRANSFER_LAMPORTS fromAcc toAcc amount answer ∈ log`, `answer = .Ok () ∧ account_write.transfer_lamports_v1 fromAcc toAcc amount = .ok (.Ok ())`.
  - Covers all four dispatched handlers exhaustively (`initialize` SPL & Native via `initializeWrites_writeOk`, `checkpoint` via `checkpointWrites_writeOk`, `deposit` via `depositWrites_writeOk` + `rootWrites_writeOk`, and `terminal` SPL & Native withdrawal/fee via `run32_writeAndTransferOk` + `settleTrace32_native_inv` + `feeTrace32_native_inv` + `terminalWrites_writeOk` + `verifyTrace_writeOk`), guaranteeing that `Faithful32.effect32` never applies a data write or lamport transfer whose underlying call did not answer `Ok ()`.
  - `#print axioms processTraceAt7_logged_writes_and_transfers_ok`: `propext`, `Classical.choice`, `Quot.sound` + 74 frozen `AspisX2` opaques (**0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`, 0 `runtime_stack_height_v1`, 0 `Clock.get`**).

### Condition 2 — Log-Completeness Script Gate (`GATE=PASS`)
- Added **`tools/dsinv/check_log_completeness.sh`** (executable bash + Python parser): scans all 18 Pool logged-trace files across `proofs/soundness/verifier-and-pool/refine/` and `proofs/sequence-invariants/` (plus auto-discovers any future `Trace`/`Trace32` file in `proofs/sequence-invariants/`), strips Lean comments while preserving line numbers, and fails (exit 1) if `write_account_data_v1`, `transfer_lamports_v1`, any raw `write_*_v1` writer helper, or any `process_pair_forest_*` handler is called from any computational definition (`def`/`abbrev`/`instance`/`opaque`) other than the audited emit layer (`AspisCombinedRuntime30.lean:def write` via `emit`, `PoolCombinedNative32.lean:def transferLamports32` via `emit32`), the unlogged non-`Trace` `Result` mirror (`PoolInvocationEnv7.lean:def dispatchAt7`), or `Prop`-valued specification predicates (`WriteOk30`, `WriteAndTransferOk32`).
- Negative self-tests (`--self-test`) verified that injecting an unlogged `write_account_data_v1`, `transfer_lamports_v1`, `process_pair_forest_terminal_v1`, or `write_deposit_accounts_v1` into a trace `def` causes exit 1.
- Recorded run output (`./tools/dsinv/check_log_completeness.sh --self-test`, exit `0`):
```text
Log-completeness gate scanned 18 logged-trace files:
  - proofs/soundness/verifier-and-pool/refine/AspisCombinedRuntime30.lean
  - proofs/soundness/verifier-and-pool/refine/AspisCombinedWrites30.lean
  - proofs/soundness/verifier-and-pool/refine/AspisCombinedHost30.lean
  - proofs/soundness/verifier-and-pool/refine/AspisCombinedTerminal30.lean
  - proofs/soundness/verifier-and-pool/refine/AspisCombinedOrder30.lean
  - proofs/soundness/verifier-and-pool/refine/AspisPoolLoggedRuntime28.lean
  - proofs/soundness/verifier-and-pool/refine/AspisPoolLoggedSimulation28.lean
  - proofs/soundness/verifier-and-pool/refine/AspisPoolLoggedCalls28.lean
  - proofs/soundness/verifier-and-pool/refine/AspisPoolTerminalLog28.lean
  - proofs/soundness/verifier-and-pool/refine/AspisStateRuntimeLogs5.lean
  - proofs/soundness/verifier-and-pool/refine/AspisStateWriteLogs5.lean
  - proofs/soundness/verifier-and-pool/refine/AspisStateHandlerLogs5.lean
  - proofs/soundness/verifier-and-pool/refine/AspisStateDispatcherLogs5.lean
  - proofs/soundness/verifier-and-pool/refine/AspisStateInitializeLog11.lean
  - proofs/soundness/verifier-and-pool/refine/AspisStateTokenLogs9.lean
  - proofs/sequence-invariants/PoolCombinedNative32.lean
  - proofs/sequence-invariants/PoolDispatchAndInit6.lean
  - proofs/sequence-invariants/PoolInvocationEnv7.lean
Verified allowlisted emit/unlogged-spec sites (6):
  ALLOW [emit layer]: proofs/soundness/verifier-and-pool/refine/AspisCombinedRuntime30.lean:35 (def write -> emit account_write.write_account_data_v1)
  ALLOW [emit32 layer]: proofs/sequence-invariants/PoolCombinedNative32.lean:64 (def transferLamports32 -> emit32 account_write.transfer_lamports_v1)
  ALLOW [unlogged Result mirror]: proofs/sequence-invariants/PoolInvocationEnv7.lean:106 (def dispatchAt7, 4 handler calls, non-Trace)
  ALLOW [Prop predicate]: proofs/sequence-invariants/PoolInvocationEnv7.lean:993 (def WriteOk30 : ... Prop, 1 spec ref(s) to write_account_data_v1)
  ALLOW [Prop predicate]: proofs/sequence-invariants/PoolInvocationEnv7.lean:1000 (def WriteAndTransferOk32 : ... Prop, 1 spec ref(s) to write_account_data_v1)
  ALLOW [Prop predicate]: proofs/sequence-invariants/PoolInvocationEnv7.lean:1000 (def WriteAndTransferOk32 : ... Prop, 1 spec ref(s) to transfer_lamports_v1)
Running negative self-tests (verifying gate catches unlogged bypasses)...
  SELF-TEST OK (unlogged_write_account_data_v1): caught -> FAIL: AspisStateWriteLogs5.lean:2 in `def badWriteTrace`: direct call/reference to `write_account_data_v1` (write_account_data_v1) outside logged writers/emit layer
  SELF-TEST OK (unlogged_transfer_lamports_v1): caught -> FAIL: PoolCombinedNative32.lean:2 in `def badLamportTrace`: direct call/reference to `transfer_lamports_v1` (transfer_lamports_v1) outside logged writers/emit layer
  SELF-TEST OK (unlogged_process_pair_forest_handler): caught -> FAIL: PoolInvocationEnv7.lean:2 in `def badDispatchTrace`: direct call/reference to `process_pair_forest_terminal_v1` (process_pair_forest_*) outside logged writers/emit layer
  SELF-TEST OK (unlogged_write_helper): caught -> FAIL: AspisStateHandlerLogs5.lean:2 in `def badHandlerTrace`: direct call/reference to `write_deposit_accounts_v1` (raw_write_helper) outside logged writers/emit layer

PASS: 0 unlogged write_account_data_v1, transfer_lamports_v1, raw write helper, or process_pair_forest_* calls in logged-trace definitions.
```

### Condition 3 — Master Scope Investigation (`MASTER=SCOPED`)
- **Rust finding**: A single deployed `aspis-pool` program supports **multiple distinct master PDAs — one per `asset_mint`**:
  - `pool_v1_pair_forest_master_address(program_id, asset_mint)` (`programs/aspis-pool/src/pair_forest.rs:359-367`) derives `Pubkey::find_program_address(&[b"aspis-pair-forest-master-v1", asset_mint.as_ref()], program_id)`.
  - `process_pair_forest_initialize_with_runtime_v1` (`pair_forest.rs:3486`, `plan_initialize_accounts_v1` `:3793-3800`) allows initializing a separate master PDA for any valid legacy SPL Token mint (`require_forest_mint_account`, `:430-456`, decimals ≤ 13), and `process_pair_forest_native_initialize_with_runtime_v1` (`:3540`, `plan_native_initialize_accounts_v1` `:3584`) initializes a separate master PDA for `NATIVE_SOL_ASSET_MINT`.
  - `decode_master_account` (`pair_forest.rs:514-540`) authenticates `accounts[0]` against `master_address_matches(program_id, &master, account.key)` (`:543-557`) using the `asset_mint` stored in `master.identity.asset_mint` (no single fixed mint constant is enforced).
  - Nullifier marker addresses (`programs/aspis-pool/src/nullifier.rs:146-158`) are derived per `(program_id, master, nullifier)` via `create_with_seed(master, seed(master, nullifier), program_id)`, so distinct masters have independent nullifier-marker namespaces.
- **Decision**: Kept `hMaster` in `PoolRootEntrypoint7` (`PoolDoubleSpendSeq4.lean:836`) and `hSingleMaster` in `PoolDoubleSpendSeq58V3` (`:680`), and stated **"single-master sequences only"** explicitly in the headline docstrings (`PoolDoubleSpendSeq4.lean:807,:1113,:1282`) and here.

### Complete List of Every Remaining Open Premise of the Two Headlines
After the 9 Dec 2026 adoptions of `AspisContracts.RuntimeFaithfulPool33` (with conditions discharged above) and `AspisContracts.RuntimePoolNestedOutcome15At7`, the two headlines **`pool_sequence_no_double_spend`** (`PoolDoubleSpendSeq4.lean:1115`) and **`same_tx_double_spend_aborts`** (`PoolDoubleSpendSeq4.lean:1283`) have the following remaining open premises (all other SDK, CPI, write, lamport-transfer, owner-write, failed-tx, preprocess, and faithfulness rows are adopted):

#### A. Unadopted Runtime / Extraction Refinement Row (1)
1. **Per-invocation top-level Pool entrypoint outcome agreement (`hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ())`, inside `PoolRootEntrypoint7`, `PoolDoubleSpendSeq4.lean:839`)** — *both headlines*:
   - Links on-chain success of a top-level Pool instruction in a committed transaction (under its per-invocation syscall values `env`) to `.ok (.Ok ())` of the Lean model `processAt7 env`. (Extraction/compilation refinement fact; unadopted.)

#### B. Cross-Program Byte-Codec Bridge (1, `pool_sequence_no_double_spend` only)
2. **`PoolVerifierCodecBridge` (`hCodecBridge`, `PoolDoubleSpendSeq4.lean:1126`)** — *`pool_sequence_no_double_spend` only* (not a premise of `same_tx_double_spend_aborts`):
   - States that encoding a 388-byte terminal request with `AspisX2` and decoding those bytes with `AspisX1` recovers the same public payload and nullifier. Already proved in Lean on `archive wip/e2e` (`E2ERequestCodecBridge.pool_encode_verifier_decode_eq`); carried as a parameter only because `AspisX1`/`AspisX2` are frozen on `main 61abe449c8f`.

#### C. Explicit Scope, Structural, and Deployment Hypotheses (Not New Runtime Axioms)
3. **Single-master sequence scope (`hMaster`, inside `PoolRootEntrypoint7`, `PoolDoubleSpendSeq4.lean:836`)** — *both headlines*:
   - **Single-master sequences only**: every Pool root in the sequence that loads terminal inputs addresses `accounts[0].key = master` (kept because one deployed Pool program supports one master PDA per `asset_mint`).
4. **Per-root terminal creation-copy visibility (`hCreateVis : ∀ rent, env.rent = .ok (.Ok rent) → TerminalCreationCopyVisible ...`, inside `PoolRootEntrypoint7`, `PoolDoubleSpendSeq4.lean:833`)** — *both headlines*:
   - Per-root replacement of global all-states `copyOneState` (avoids the Pass 4 clash with `ownerRow`; follows from adopted `copyOneState` via `TerminalCreationCopyVisible.of_copyOneState` when fresh creation runs, and jointly witnessed with `ownerRow` for both `created = none` and `created = some sz`).
5. **Call-tree endpoint coherence (`TreeEndpoints e` in `RootClassDS4.nonPoolRoot`, `PoolDoubleSpendSeq4.lean:867`) & nested stack-height witness (`∃ env height top, env.stackHeight = .ok height ∧ TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top` in `NestedPoolGate7`, `:691`)** — *both headlines*:
   - Structural well-formedness of non-Pool `Execution21` trees (`pre`/`post` matching across `.seq`/`.call`), and the Solana runtime fact that nested CPIs execute at stack height `height ≠ TRANSACTION_LEVEL_STACK_HEIGHT`.
6. **Deployment pubkey identities (`systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok`, `PoolDoubleSpendSeq4.lean:1121-1124` & `:1286-1289`)** — *both headlines*:
   - Deployed `pool` program ID is distinct from the System Program ID and Legacy SPL Token Program ID.
7. **Sequence / transaction structural premises**:
   - `hThread : Transactions13 ts before after` (`pool_sequence_no_double_spend` only) and `hDup : ¬ (txNullifiers pool t).Nodup` (`same_tx_double_spend_aborts` only).
8. **Residual frozen-`AspisX2` `Rent.get` scope note** (from Pass 7 Task 4):
   - `terminal` has 0 internal `Rent.get` calls; on fresh-PDA-creation branches of `initialize`, `checkpoint`, and `deposit`, the 4 frozen `create_or_allocate_pda*_v1` helpers still reference 0-arg `Rent.get` (consistent for any single cluster `Rent` across the sequence; modeling a mid-sequence cluster governance change of `Rent` between two fresh-PDA-creating roots would require re-extracting those 4 helpers).

### Exact `#print axioms` Audit & Compile Receipts — Pass 8 (`BUILD_USER@BUILD_HOST`, `OFFLOADS/codex-ds-inv8-20261209`, `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, base rev `3bdde0cb3e4`, reusing unchanged Pass 6/7 `.olean` cache)
- **Axioms audit (45 declarations across 3 modules, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, ZERO new axioms)**:
  - `PoolInvocationEnv7` (18 declarations: all 16 Pass 7 declarations + **`processTraceAt7_logged_writes_and_transfers_ok`** [std 3 + 74, **0 `runtime_stack_height_v1`, 0 `Clock.get`**] + **`processTrace32_logged_writes_and_transfers_ok`** [std 3 + 76]).
  - `PoolDoubleSpendSeq4` (12 declarations: **`pool_sequence_no_double_spend`** [std 3 + 75, **0 `runtime_stack_height_v1`, 0 `Clock.get`**], **`same_tx_double_spend_aborts`** [std 3 + 74, **0 `runtime_stack_height_v1`, 0 `Clock.get`**], and all 10 helper lemmas).
  - `PoolDoubleSpendNonVacuity5` (15 declarations: all 15 non-vacuity and consistency witnesses re-verified against Pass 8 `.olean`s).

| Module | Exit | Wall | Peak RSS | Swap | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `PoolInvocationEnv7` | 0 | 4.63s | 5,005,928 KiB (4.77 GiB) | 0 | `6f711c1e1199` |
| `PoolDoubleSpendSeq4` | 0 | 3.85s | 4,948,700 KiB (4.72 GiB) | 0 | `842a03626922` |
| `PoolDoubleSpendNonVacuity5` | 0 | 4.39s | 4,972,728 KiB (4.74 GiB) | 0 | `b271bef96c83` |

*(0 files in `build/proofs/selection/SELECTION-RELEASE-20261208.tsv` were modified.)*

---

## Seventh pass (gm-dsinv7)
- **VERDICT**: **F4=COVERED, NONVACUOUS=YES (including top-level Pool + nested Pool CPI in one sequence)**.
  1. **Task 1 — Per-invocation dynamic syscall environment (`PoolInvocationEnv7.lean`, zero frozen-selection files touched)**:
     - **Root cause eliminated**: In frozen `AspisX2`, `processor.runtime_stack_height_v1`, `solana_clock.Clock.Insts.Solana_sysvarSysvar.get`, and `solana_rent.Rent.Insts.Solana_sysvarSysvar.get` are 0-argument Lean constants. In Pass 6, `PoolRootEntrypoint6` (`processor.process_instruction = .ok (.Ok ())`) forced `runtime_stack_height_v1 = .ok top`, whereas `NestedPoolGate` required `runtime_stack_height_v1 = .ok height` with `height ≠ top` on any nested Pool CPI — silently making any sequence containing both a top-level Pool call and a nested Pool CPI (attacker shape F4) unsatisfiable (mechanically refuted in `pass6_constant_stack_height_clash`, `PoolDoubleSpendNonVacuity5.lean:1625`).
     - Added **`AspisRefine.Pool.InvocationEnv7.InvocationSyscalls7`** (`PoolInvocationEnv7.lean:83`) bundling the three per-invocation dynamic syscall responses `(stackHeight, clock, rent)`, with canonical frozen instance **`frozenSyscalls7`** (`:90`).
     - Defined per-invocation instantiations **`dispatchAt7`** (`:100`), **`processAt7`** (`:194`), **`dispatchTraceAt7`** (`:247`), and **`processTraceAt7`** (`:328`), calling the real frozen `processor.require_transaction_level_invocation_v1` and all four frozen `pair_forest.process_pair_forest_*` handlers unchanged. Proved definitional equality at `frozenSyscalls7` (`dispatchAt7_frozen`, `processAt7_frozen`, `dispatchTraceAt7_frozen`, `processTraceAt7_frozen`, all `rfl`), trace simulation (`dispatchTraceAt7_simulation`, `processTraceAt7_simulation`), exact 4-way dispatch inversion (`dispatchTraceAt7_cases`, `processTraceAt7_cases`, `processAt7_dispatch_faithful`), top-level height inversion (`processAt7_stackHeight_eq_top`), and nested rejection (`nested_not_success7`, `nested_no_success_log7`).
     - **Status of `RuntimePoolNestedOutcome15` (ADOPTED 9 Dec 2026) vs `RuntimePoolNestedOutcome15At7` (UNADOPTED — needs owner's word)**:
       - The owner **ADOPTED `AspisContracts.RuntimePoolNestedOutcome15`** on **9 Dec 2026** (`proofs/soundness/verifier-and-pool/refine/contracts/RuntimePoolNestedOutcome15.lean:24`).
       - Because the adopted statement hardcodes the 0-argument constant `processor.runtime_stack_height_v1` and 0-argument `processor.process_instruction`, it cannot be instantiated at `height ≠ top` in the same Lean environment as a top-level `processor.process_instruction` call (nor at two distinct CPI depths `2` and `3`).
       - Its per-invocation generalization **`AspisContracts.RuntimePoolNestedOutcome15At7`** (`PoolInvocationEnv7.lean:451`, written side-by-side below) takes `(env : InvocationSyscalls7)` and asserts that at a nested Pool CPI frame (`ix.program_id = pool`, `env.stackHeight = .ok height`, `TRANSACTION_LEVEL_STACK_HEIGHT = .ok top`, `height ≠ top`), raw success `success = true` implies `processAt7 env pool accounts ix.data.slice = .ok (.Ok ())`. At `env = frozenSyscalls7`, it reduces **definitionally (`rfl`)** to the owner-adopted `RuntimePoolNestedOutcome15` (`RuntimePoolNestedOutcome15At7_frozen`, `:489`). Because its Lean statement changes to take `env`, **`RuntimePoolNestedOutcome15At7` is marked UNADOPTED and needs the owner's word** (not called adopted).
       - Likewise, whole-entrypoint faithfulness is generalized to per-invocation **`AspisContracts.RuntimeFaithfulPool33`** (`PoolInvocationEnv7.lean:430`, UNADOPTED — needs owner's word; reduces definitionally to `RuntimeFaithfulPool32` at `frozenSyscalls7`, `RuntimeFaithfulPool33_frozen`, `:479`), with satisfier `pool_satisfier33` (`:495`).
  2. **Task 2 — Re-proved `pool_sequence_no_double_spend` and `same_tx_double_spend_aborts` (`PoolDoubleSpendSeq4.lean`)**:
     - Replaced `PoolRootEntrypoint6` with per-invocation **`PoolRootEntrypoint7`** (`PoolDoubleSpendSeq4.lean:806`, carrying per-root `env : InvocationSyscalls7`, `env.rent`-guarded `TerminalCreationCopyVisible`, `processAt7 env`, and `RuntimeFaithfulPool33 env`).
     - Replaced `NestedPoolGate` with per-invocation **`NestedPoolGate7`** (`:691`, carrying per-nested-call `env : InvocationSyscalls7` and `RuntimePoolNestedOutcome15At7 env`).
     - Proved **`tree_preserves_occupiedMarker`** (`:735`) and **`nonPool_root_preserves_occupiedMarker`** (`:774`) directly WITHOUT requiring `AllCallsSucceeded` on nested calls: a failed nested call (`s = false`, including a rejected nested Pool CPI) rolls back by `Execution21.post`, while a succeeding nested call (`s = true`) cannot target `pool` (by `NestedPoolGate7` + `nested_outcome_violator7`).
     - Weakened `TxClassDS4.committed` (`:881`) from `AllCallsSucceeded` to per-root `Execution21.RootSuccess` (strictly weakening the hypotheses of both headline theorems, and admitting committed non-Pool roots that catch a failed nested Pool CPI in addition to transaction-aborting failed CPIs under `TxClassDS4.failed`).
     - Re-proved **`pool_sequence_no_double_spend`** (`:1101`) and **`same_tx_double_spend_aborts`** (`:1268`) with ZERO `sorry`, ZERO new axioms, ZERO `native_decide`, and NEITHER `processor.runtime_stack_height_v1` NOR `solana_clock.Clock.Insts.Solana_sysvarSysvar.get` in their `#print axioms` footprints.
  3. **Task 3 — Mandatory F4 Non-Vacuity & Multi-Slot Consistency Witnesses (`PoolDoubleSpendNonVacuity5.lean`)**:
     - Added **`pool_sequence_no_double_spend_nonvacuous_f4_nested`** (`:1377`) and direct theorem instantiation **`pool_sequence_no_double_spend_instantiated_f4_nested`** (`:1549`): constructs a concrete 2-transaction sequence `ts = ts1 ++ [t2]` satisfying **EVERY** hypothesis of `pool_sequence_no_double_spend` containing BOTH:
       1. A committed top-level Pool terminal root (`committedNullifiers pool ts = [n] ≠ []`, with `processor.runtime_stack_height_v1 = .ok top` — working for both `created = none` and `created = some sz`), AND
       2. A committed non-Pool root (`ixAttacker.program_id = attacker ≠ pool`) whose body ACTUALLY contains a nested Pool CPI `eNested = .call ixNested infosNested [] after after false (.atom after after)` (`ixNested.program_id = pool`, `success = false`), exercising `NestedPoolGate7` non-vacuously with `envNested.stackHeight = .ok nestedHeight`, `nestedHeight ≠ top`, and `processAt7 envNested pool infosNested ixNested.data.slice ≠ .ok (.Ok ())`.
     - Added **`pass6_constant_stack_height_clash`** (`:1625`, proving Pass 6's 0-arg `runtime_stack_height_v1` yields `False` on F4) and **`multi_slot_clock_rent_consistent7`** (`:1641`, witnessing simultaneous distinct `Clock.slot`, distinct `Rent`, and distinct top-level vs nested `stackHeight` in `InvocationSyscalls7` while Pass 6's 0-arg constants yield `False`).
     - Kept **ALL 8** earlier Pass 5 & Pass 6 witnesses working and re-verified (`pool_sequence_no_double_spend_nonvacuous`, `pool_sequence_no_double_spend_nonvacuous_any`, `pool_sequence_no_double_spend_nonvacuous_native`, `same_tx_double_spend_aborts_nonvacuous`, `carried_borrow_changing_state_consistent`, `pool_sequence_no_double_spend_instantiated`, `pool_sequence_no_double_spend_instantiated_native`, `same_tx_double_spend_aborts_instantiated`).

### Side-by-Side Statement: Owner-Adopted `RuntimePoolNestedOutcome15` vs Restated `RuntimePoolNestedOutcome15At7`

#### Owner-Adopted (9 Dec 2026): `AspisContracts.RuntimePoolNestedOutcome15` (`proofs/soundness/verifier-and-pool/refine/contracts/RuntimePoolNestedOutcome15.lean:24-32`)
```lean
def _root_.AspisContracts.RuntimePoolNestedOutcome15
    (pool : solana_pubkey.Pubkey) (height top : Usize) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool →
      processor.runtime_stack_height_v1 = .ok height →
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
      height ≠ top → success = true →
      processor.process_instruction pool accounts ix.data.slice = .ok (.Ok ())
  | _ => True
```

#### Restated Per-Invocation (UNADOPTED — NEEDS OWNER'S WORD): `AspisContracts.RuntimePoolNestedOutcome15At7` (`proofs/sequence-invariants/PoolInvocationEnv7.lean:451-459`)
```lean
def _root_.AspisContracts.RuntimePoolNestedOutcome15At7
    (env : InvocationSyscalls7)
    (pool : solana_pubkey.Pubkey) (height top : Usize) : Execution21 → Prop
  | .call ix accounts _ _ _ success _ =>
      ix.program_id = pool →
      env.stackHeight = .ok height →
      solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top →
      height ≠ top → success = true →
      processAt7 env pool accounts ix.data.slice = .ok (.Ok ())
  | _ => True
```
*Definitional specialization (`RuntimePoolNestedOutcome15At7_frozen`, `PoolInvocationEnv7.lean:489`)*: at `env = frozenSyscalls7`, `RuntimePoolNestedOutcome15At7 frozenSyscalls7 pool height top e = RuntimePoolNestedOutcome15 pool height top e` by `cases e <;> rfl`.

### Before / After Comparison (Pass 6 `0343e1a8613` → Pass 7)

| Component / Definition | Before (Pass 6, `0343e1a8613`) | After (Pass 7) |
|---|---|---|
| **Dynamic syscalls (`stackHeight`, `Clock`, `Rent`)** | Hardcoded 0-arg constants `processor.runtime_stack_height_v1`, `Clock.get`, `Rent.get` in `process_instruction` / `dispatch_pool_instruction_v1` / `NestedPoolGate` | Per-invocation `InvocationSyscalls7` (`PoolInvocationEnv7.lean:83`) threaded through `processAt7`, `dispatchAt7`, `processTraceAt7`, `dispatchTraceAt7`, `PoolRootEntrypoint7`, `NestedPoolGate7`. Definitionally identical at `frozenSyscalls7`. |
| **Top-level Pool root** | `PoolRootEntrypoint6`: `processor.process_instruction ... = .ok (.Ok ())`, `Rent.get`-guarded `hCreateVis`, `RuntimeFaithfulPool32` | `PoolRootEntrypoint7` (`PoolDoubleSpendSeq4.lean:806`): per-root `env : InvocationSyscalls7`, `env.rent`-guarded `hCreateVis`, `processAt7 env ... = .ok (.Ok ())`, `RuntimeFaithfulPool33 env`. |
| **Nested Pool CPI gate (F4 / F5)** | `NestedPoolGate`: required global `processor.runtime_stack_height_v1 = .ok height` (`height ≠ top`) + `RuntimePoolNestedOutcome15` — **clashed with top-level Pool roots (`False`)** | `NestedPoolGate7` (`PoolDoubleSpendSeq4.lean:691`): per-nested-call `env : InvocationSyscalls7` with `env.stackHeight = .ok height` (`height ≠ top`) + `RuntimePoolNestedOutcome15At7 env`. Zero clash with top-level Pool roots or multiple CPI depths. |
| **Committed tx nested-call condition** | `TxClassDS4.committed` required `AllCallsSucceeded e` (forbidding any failed nested CPI inside a committed non-Pool root) | `TxClassDS4.committed` (`PoolDoubleSpendSeq4.lean:881`) requires only per-root `e.RootSuccess`; `tree_preserves_occupiedMarker` (`:735`) handles failed nested calls via `Execution21.post` rollback directly. |
| **Headline theorems** | `pool_sequence_no_double_spend` / `same_tx_double_spend_aborts` silently excluded any sequence with both a top-level Pool root and a nested Pool CPI (F4) | Re-proved over `PoolRootEntrypoint7` + `NestedPoolGate7` + `RootSuccess`; `runtime_stack_height_v1` and `Clock.get` eliminated from `#print axioms`; F4 and multi-slot sequences genuinely covered. |
| **Non-vacuity witnesses** | 8 witnesses (no witness combined top-level Pool + nested Pool CPI) | All 8 Pass 5/6 witnesses preserved + **`pool_sequence_no_double_spend_nonvacuous_f4_nested`** (`:1377`), **`pool_sequence_no_double_spend_instantiated_f4_nested`** (`:1549`), **`pass6_constant_stack_height_clash`** (`:1625`), **`multi_slot_clock_rent_consistent7`** (`:1641`). |

### Verbatim Pass 7 Per-Root & Transaction Class Definitions (Zero Elisions)

#### 1. `AspisSequenceInvariants.PoolSeq4.NestedPoolGate7` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:691-702`)
```lean
def NestedPoolGate7 (pool : solana_pubkey.Pubkey) : Execution21 → Prop
  | .atom _ _ => True
  | .seq x y => NestedPoolGate7 pool x ∧ NestedPoolGate7 pool y
  | .call ix infos sg b a s body =>
      (ix.program_id = pool →
        ∃ (env : InvocationSyscalls7) (height top : Usize),
          env.stackHeight = .ok height ∧
          solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧
          height ≠ top ∧
          AspisContracts.RuntimePoolNestedOutcome15At7 env pool height top
            (.call ix infos sg b a s body)) ∧
      NestedPoolGate7 pool body
```

#### 2. `AspisSequenceInvariants.PoolSeq4.PoolRootEntrypoint7` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:806-833`)
```lean
inductive PoolRootEntrypoint7
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (e : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (env : InvocationSyscalls7)
      (hEq : e = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hEO : EntryOwner8 infos e.pre)
      (hED : AspisContracts.EntryData cellBytes infos e)
      (hEL : AspisContracts.EntryLamports cellLamports infos e)
      (hCreateVis : ∀ rent,
        env.rent = .ok (.Ok rent) →
        TerminalCreationCopyVisible createExecute u s v w e.pre pool infos ix.data.slice rent ())
      (hMaster :
        (∃ inputs, pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) →
        ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
      (hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool33 env pool infos ix.data.slice
        u s v w lamportPost e) :
      PoolRootEntrypoint7 pool master cellBytes cellLamports createExecute u s v w lamportPost e
```

#### 3. `AspisSequenceInvariants.PoolSeq4.TxClassDS4` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:875-896`)
```lean
inductive TxClassDS4
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (t : ObservedTransaction13) : Prop where
  | failed (sys : solana_pubkey.Pubkey)
      (hSys : solana_sdk_ids.system_program.id = .ok sys)
      (hFail : t.1.committed = false)
      (hRow : FailedTransactionRow43 sys t.1) :
      TxClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost t
  | committed (sys : solana_pubkey.Pubkey)
      (hComm : t.1.committed = true)
      (hPre : AspisContracts.RUNTIME_CUSTODY21.preprocess13 sys t.1)
      (hThread : Thread21 t.1.instructions t.1.entry t.1.tentative)
      (hSucc : ∀ e ∈ t.1.instructions, e.RootSuccess)
      (hRoots : ∀ e ∈ t.1.instructions,
        RootClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost e) :
      TxClassDS4 pool master cellBytes cellLamports createExecute u s v w lamportPost t
```
*(The top-level signatures of `pool_sequence_no_double_spend` at `PoolDoubleSpendSeq4.lean:1101-1170` and `same_tx_double_spend_aborts` at `:1268-1312` are unchanged in argument list and conclusion, now quantified over the Pass 7 `TxClassDS4` above.)*

### Task 4 — Complete All-States & Constant-Syscall Audit (Every 0-Arg Axiom & Every Hypothesis)

#### A. All 10 Zero-Argument Axioms in Frozen `AspisX2/FunsExternal.lean` & `AspisShared/FunsExternal.lean`
| 0-Arg Axiom | Category | Call sites in frozen `AspisX2/Funs.lean` | Pass 7 Status |
|---|---|---|---|
| `processor.runtime_stack_height_v1` | **Dynamic per-invocation** | Only `processor.process_instruction` (`:32720`), passed to `require_transaction_level_invocation_v1` | **ELIMINATED from headline theorems** — replaced by per-invocation `env.stackHeight` in `processAt7`, `PoolRootEntrypoint7`, `NestedPoolGate7`, `RuntimePoolNestedOutcome15At7`. Absent from `#print axioms` of `pool_sequence_no_double_spend` and `same_tx_double_spend_aborts`. |
| `solana_clock.Clock.Insts.Solana_sysvarSysvar.get` | **Dynamic per-slot / per-invocation** | Only `processor.dispatch_pool_instruction_v1` (`:32682`, `ASQ8` terminal arm); 0 calls inside any of the 4 handlers | **ELIMINATED from headline theorems** — replaced by per-invocation `env.clock` in `dispatchAt7`/`processAt7`. Distinct `clock1.slot ≠ clock2.slot` simultaneously consistent (`multi_slot_clock_rent_consistent7`). Absent from `#print axioms` of both headline theorems. |
| `solana_rent.Rent.Insts.Solana_sysvarSysvar.get` | **Dynamic per-epoch (fixed on mainnet in practice)** | Dispatcher (`:32625,:32644,:32663,:32686`) **AND** 4 frozen PDA-creation helpers: `create_or_allocate_pda_v1` (`:30072`, `initialize`), `create_or_allocate_pda_copy_owner_and_account_v1` (`:30325`, `initialize`), `create_or_allocate_pda_copy_v1` (`:18580`, `checkpoint`/`deposit`), `create_or_allocate_pda_copy_two_v1` (`:18454`, `deposit`). **0 calls in `terminal`** (`process_pair_forest_terminal_v1`). | **Dispatcher boundary + `hCreateVis` + all `terminal` calls: 100% per-invocation (`env.rent`).** **Honest residual note**: on fresh-PDA-creation branches of `initialize`, `checkpoint`, and `deposit`, the 4 frozen `create_or_allocate_pda*_v1` helpers still call the 0-arg `Rent.get` internally (frozen on `main 61abe449c8f`); those proofs never constrain which `Rent` value is returned, so any single cluster `Rent` value works across all invocations, whereas modeling a mid-sequence cluster governance change of `Rent` between two fresh-PDA-creating `deposit`/`checkpoint`/`initialize` roots would require parameterizing those 4 helpers in a future `AspisX2` re-extraction. |
| `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT` | **True compile-time constant (`= 1`)** | `require_transaction_level_invocation_v1` (`:32598`) | **SAFE** — protocol constant across all invocations, slots, and epochs. |
| `solana_sdk_ids.system_program.id`, `bpf_loader.id`, `bpf_loader_upgradeable.id`, `loader_v4.id`, `native_loader.id`, `sysvar.instructions.ID` | **True compile-time program/sysvar IDs** | Program/loader/sysvar identity checks | **SAFE** — fixed protocol constants across all invocations, slots, and epochs. |

#### B. All-States / Quantifier Consistency Audit of Every Hypothesis of `pool_sequence_no_double_spend` & `same_tx_double_spend_aborts`
| Hypothesis Group | Scope / Quantification | All-States or Constant-Syscall Defect? | Verification |
|---|---|---|---|
| `hThread : Transactions13 ts before after` | Reached `ts` only | **NO** — chains `t.1.before`/`t.1.after` across arbitrary changing states. | Witnessed on multi-tx `ts = [t1, t2]`. |
| `systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok` | True protocol/deployment constants | **NO** — fixed pubkeys. | Consistent in all witnesses. |
| `hCodecBridge`, `eqRow`, `bytesRow`, `clone`, `metas`, `builders`, `*Meta` | Pure Rust/SDK functions of explicit arguments | **NO** — stateless pure functions. | Consistent in all witnesses. |
| `createBoundary`, `verifierBoundary`, `boundary` | Equate CPI semantics with `account_write.invoke_*` on `(ix, infos, ...)` | **NO** — each root has its own `infos` (carrying distinct entry `AccountInfo` cell handles whenever state changes, guaranteed by `EntryData`/`EntryLamports`). | Satisfied constructively (`rfl` / `concrete_verifierBoundary`). |
| `unsignedFrame`, `signedFrame`, `createFrame`, `verifierFrame`, `frame`, `writeBoundary`, `writeFrame`, `lamportBoundary`, `ownerRow` | Universal over `before : PhysicalAccountState`, mutually consistent | **NO** — no mutual contradiction (Pass 5 removed the global `copyOneState` clash; `ownerRow` + `TerminalCreationCopyVisible` coexist on both `created = none` and `created = some sz`). | Satisfied constructively by `concreteWritePost`, `concreteTransferLamportsPost`, `idInvokePost`, and `signed` in `nonvacuous_any` / `nonvacuous_native` / `nonvacuous_f4_nested`. |
| `hBorrowCarried : PoolBorrowCarried cellBytes`, `hLamportsCarried : PoolLamportsCarried cellLamports` | Per-`Rc<RefCell<_>>` handle maps (NOT all-states!) | **NO** — distinct roots at the same account key carry distinct cell handles when state mutates. | Witnessed in `carried_borrow_changing_state_consistent`. |
| `hClasses : ∀ t ∈ ts, TxClassDS4 ... t` (`PoolRootEntrypoint7` + `RootClassDS4.nonPoolRoot` + `NestedPoolGate7`) | Strictly scoped to reached `t ∈ ts` and per-root / per-nested-call `env : InvocationSyscalls7` | **NO** — Pass 7 eliminated the `runtime_stack_height_v1` / `Clock.get` / dispatcher-`Rent.get` constant clashes and weakened `AllCallsSucceeded` to per-root `RootSuccess`. | Jointly witnessed in `pool_sequence_no_double_spend_nonvacuous_f4_nested` (top-level Pool terminal + failed nested Pool CPI in one sequence) and `multi_slot_clock_rent_consistent7`. |

### Final List of Unadopted Rows in Plain English (Pass 7)

The owner **ADOPTED `AspisContracts.RuntimePoolNestedOutcome15` on 9 Dec 2026**. Because Pass 7 parameterizes the entrypoint and nested-CPI outcome by per-invocation `env : InvocationSyscalls7` (fixing the 0-arg `runtime_stack_height_v1` clash), **3 unadopted runtime/refinement rows** remain needing the owner's word (plus 1 cross-program byte-codec identity already proved on `archive wip/e2e`):

1. **`AspisContracts.RuntimeFaithfulPool33`** (`proofs/sequence-invariants/PoolInvocationEnv7.lean:430`; per-invocation generalization of `RuntimeFaithfulPool32`, reducing to it by `rfl` at `frozenSyscalls7`):
   *Plain English*: Whenever a top-level Pool instruction succeeds on-chain under that invocation's actual runtime stack height, `Clock`, and `Rent` (`env`), the post-instruction on-chain account state equals the result of sequentially applying every CPI (`invoke`, `invoke_signed`, verifier `invoke_for_return_data_v1`), every direct account-byte write (`write_account_data_v1`), and every direct lamport transfer (`transfer_lamports_v1`) recorded by the Lean model `processTraceAt7 env` starting from the pre-instruction state — with no hidden extra account mutations.
   *Runtime vs compilation fact*: Hybrid (sequential execution with no hidden writes is a Solana runtime fact; that the deployed SBF binary matches the Aeneas-extracted Lean trace `processTraceAt7 env` is a compilation/extraction refinement fact).

2. **Per-invocation top-level Pool entrypoint outcome agreement (`hProc : processAt7 env pool infos ix.data.slice = .ok (.Ok ())` inside `PoolRootEntrypoint7`, `proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:830`)**:
   *Plain English*: Whenever a top-level Pool instruction in a committed transaction succeeds on-chain under that invocation's actual runtime stack height, `Clock`, and `Rent` (`env`), running the per-invocation Lean model `processAt7 env` of `processor.process_instruction` on the same program ID, entry `AccountInfo` slice, and instruction bytes returns `Ok(())` rather than failing or diverging.
   *Runtime vs compilation fact*: Compilation/extraction refinement fact linking the deployed SBF binary's success to `Ok(())` of the Lean translation instantiated at that invocation's syscall responses.

3. **`AspisContracts.RuntimePoolNestedOutcome15At7`** (`proofs/sequence-invariants/PoolInvocationEnv7.lean:451`, inside `NestedPoolGate7`; **UNADOPTED — needs owner's word**; per-invocation generalization of `AspisContracts.RuntimePoolNestedOutcome15` which the owner **ADOPTED on 9 Dec 2026**, reducing to it by `rfl` at `frozenSyscalls7`):
   *Plain English*: Whenever any non-Pool program invokes the Pool program via a nested CPI (below top level, where that invocation's `sol_get_stack_height` response `env.stackHeight` is strictly different from `TRANSACTION_LEVEL_STACK_HEIGHT`), the Solana runtime cannot record that nested Pool call as succeeding (`success = true`) unless the per-invocation Lean model `processAt7 env` also succeeds (which is impossible because `require_transaction_level_invocation_v1` rejects any `height ≠ top`). Equivalently, every nested CPI into the Pool fails (`success = false`) and rolls back its frame (`post = pre`).
   *Runtime vs compilation fact*: Hybrid (that Solana increments stack height above `TRANSACTION_LEVEL_STACK_HEIGHT` on CPI and rolls back failed frames is a Solana runtime fact; that the deployed Pool binary executes `require_transaction_level_invocation_v1` before mutating state and returns the error is a compilation/refinement fact — the exact same claim as owner-adopted `RuntimePoolNestedOutcome15`, lifted from a single global stack-height constant to per-invocation `env.stackHeight`).

4. *(Non-runtime cross-program byte-codec bridge)* **`PoolVerifierCodecBridge`** (`hCodecBridge`, `proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:1112`):
   *Plain English*: Encoding a 388-byte terminal request with the Pool crate's encoder (`AspisX2`) and decoding those exact bytes with the Verifier crate's decoder (`AspisX1`) recovers the same public payment payload and nullifier. Already proved in Lean on `archive wip/e2e` (`E2ERequestCodecBridge.pool_encode_verifier_decode_eq`), carried as a parameter only because `AspisX1`/`AspisX2` are frozen on `main 61abe449c8f`.

### Exact `#print axioms` Audit — Pass 7 (Zero `sorryAx`, Zero `native_decide`, Zero New Axioms)
All 43 audited declarations across the 3 new/updated Pass 7 modules depend ONLY on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus existing frozen `AspisX2`/`AspisX1` opaque SDK/runtime constants (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`):
- **`PoolInvocationEnv7`** (16 declarations): `dispatchAt7_frozen` (std 3 + 75), `processAt7_frozen` (std 3 + 76), `dispatchTraceAt7_simulation` (std 3 + 73, 0 `stack_height`/`Clock`), `processTraceAt7_simulation` (std 3 + 74, 0 `stack_height`/`Clock`), `RuntimeFaithfulPool33_frozen` (std 3 + 76), `RuntimePoolNestedOutcome15At7_frozen` (std 3 + 76), `pool_satisfier33` (std 3 + 74, 0 `stack_height`/`Clock`), `dispatchTraceAt7_cases` (std 3 + 73, 0 `stack_height`/`Clock`), `processTraceAt7_cases` (std 3 + 74, 0 `stack_height`/`Clock`), `processAt7_dispatch_faithful` (std 3 + 74, 0 `stack_height`/`Clock`), `processAt7_stackHeight_eq_top` (std 3 + 74, 0 `stack_height`/`Clock`), `nested_not_success7` (std 3 + 74, 0 `stack_height`/`Clock`), `nested_no_success_log7` (std 3 + 74, 0 `stack_height`/`Clock`), `nested_outcome_satisfier7` (std 3 + 74, 0 `stack_height`/`Clock`), `nested_outcome_violator7` (std 3 + 74, 0 `stack_height`/`Clock`), `nested_effective_identity7` (std 3 + 74, 0 `stack_height`/`Clock`).
- **`PoolDoubleSpendSeq4`** (12 declarations): `rootNullifier_of_call` (std 3 + 14), `initialize_rootNullifier_none` (std 3 + 43), `deposit_rootNullifier_none` (std 3 + 48), `checkpoint_rootNullifier_none` (std 3 + 41), `preparation_marker_key_eq_min` (std 3 + 44), `terminal_root_s1_facts` (std 3 + 60, 0 `stack_height`/`Clock`/`Rent`), `nested_pool_call_aborts` (std 3 + 74, 0 `stack_height`/`Clock`), `tree_preserves_occupiedMarker` (std 3 + 74, 0 `stack_height`/`Clock`), `nonPool_root_preserves_occupiedMarker` (std 3 + 74, 0 `stack_height`/`Clock`), `committedNullifiers_verifier_link` (std 3 + 15), **`pool_sequence_no_double_spend`** (std 3 + 75, **0 `runtime_stack_height_v1`, 0 `Clock.get`**), **`same_tx_double_spend_aborts`** (std 3 + 74, **0 `runtime_stack_height_v1`, 0 `Clock.get`**).
- **`PoolDoubleSpendNonVacuity5`** (15 declarations): `concreteWritePost_writeBoundary` (std 3 + 4), `concreteWritePost_writeFrame` (std 3 + 3), `concrete_verifierBoundary` (std 3 + 4), `pool_sequence_no_double_spend_nonvacuous` (std 3 + 77), `pool_sequence_no_double_spend_nonvacuous_any` (std 3 + 77), `pool_sequence_no_double_spend_nonvacuous_native` (std 3 + 77), `same_tx_double_spend_aborts_nonvacuous` (std 3 + 74), `carried_borrow_changing_state_consistent` (std 3 + 6), `pool_sequence_no_double_spend_instantiated` (std 3 + 77), `pool_sequence_no_double_spend_instantiated_native` (std 3 + 77), `same_tx_double_spend_aborts_instantiated` (std 3 + 74), **`pool_sequence_no_double_spend_nonvacuous_f4_nested`** (std 3 + 77), **`pool_sequence_no_double_spend_instantiated_f4_nested`** (std 3 + 77), **`pass6_constant_stack_height_clash`** (std 3 + 76), **`multi_slot_clock_rent_consistent7`** (std 3 + 3).

### Compile Receipts — Pass 7 (`BUILD_USER@BUILD_HOST`, `OFFLOADS/codex-ds-inv7-20261209`, `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, base rev `0343e1a8613`, reusing unchanged Pass 6 `.olean` cache)
| Module | Exit | Wall | Peak RSS | Swap | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `PoolInvocationEnv7` | 0 | 3.75s | 4,854,244 KiB (4.63 GiB) | 0 | `0e590de48173` |
| `PoolDoubleSpendSeq4` | 0 | 5.44s | 4,886,372 KiB (4.66 GiB) | 0 | `fe4733e7081c` |
| `PoolDoubleSpendNonVacuity5` | 0 | 7.07s | 4,906,504 KiB (4.68 GiB) | 0 | `b271bef96c83` |

*(All 8 upstream Pass 6 modules — `PoolCombinedNative32`, `PoolNativeLamportBounds32`, `PoolCarriedBorrow`, `PoolDoubleSpendSeq58V2`, `PoolDoubleSpendPreserve58`, `PoolDoubleSpendSeq58V3`, `PoolDispatchAndInit6`, `DoubleSpendInductionMulti` — were unchanged from `0343e1a8613` and reused directly from the pinned cache; 0 files in `SELECTION-RELEASE-20261208.tsv` were modified.)*

---

## Sixth pass (gm-dsinv6)
- **VERDICT**: **NATIVE=COVERED, DISPATCH=PROVED, NONVACUOUS=YES (including Native SOL)**.
  1. **Task 1 — Native-SOL lamport-transfer logging & restated faithfulness (`PoolCombinedNative32.lean`, `PoolNativeLamportBounds32.lean`, zero frozen-selection files touched)**:
     - Extended the combined logged runtime in new files (`AspisRefine.Pool.Combined32`, `Entry32`) with `.TRANSFER_LAMPORTS fromAcc toAcc amount answer` logging both direct native-SOL settlement calls in `pair_forest.rs` (`settle_terminal_withdrawal_v1` Native arm at `pair_forest.rs:3279` and `settle_terminal_fee_v1` Native arm at `pair_forest.rs:3169`), with simulation theorems `settleTrace32_simulation` (`:129`), `feeTrace32_simulation` (`:173`), `terminalTrace32_simulation` (`:360`), `run32_simulation` (`:389`), `dispatchTrace32_simulation` (`:794`), and `processTrace32_simulation` (`:840`).
     - Interpreted `.TRANSFER_LAMPORTS` in the extended fold `Faithful32.effect32` / `fold32` (`:872,:881`) by the **already adopted** lamport boundary contract **`AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2`** (`proofs/soundness/verifier-and-pool/refine/contracts/NativeSolRuntimeBoundaryV2.lean`, audited in `build/proofs/audits/AccountWriteBoundary_transferLamports*`), using slice-scoped `PoolLamportsCarried` + per-root adopted `EntryLamports` (`PoolNativeLamportBounds32.lean:30,:303`).
     - Restated unadopted `RuntimeFaithful31` as **`AspisContracts.RuntimeFaithful32`** (`PoolCombinedNative32.lean:925`) over `run32`/`fold32` and unified whole-entrypoint **`AspisContracts.RuntimeFaithfulPool32`** (`:940`) over `processTrace32`/`fold32`, with satisfiers `satisfier32` (`:957`) and `pool_satisfier32` (`:978`).
     - Proved explicit native-SOL log-membership lemmas **`native_terminal_withdrawal_run32_has_lamport_entry`** (`:586`) and **`native_terminal_fee_run32_has_lamport_entry`** (`:641`): whenever a native-SOL withdrawal or native-SOL fee succeeds in `run32`, the emitted `Entry32` log contains the exact `.TRANSFER_LAMPORTS` entry (with vault account, destination/payout account, and planned amount), so `RuntimeFaithful32` and `RuntimeFaithfulPool32` are no longer false on native-SOL settlement.
     - Re-proved **every** theorem in `proofs/sequence-invariants/` that previously used `RuntimeFaithful31` (`PoolCarriedBorrow.lean`, `PoolDoubleSpendSeq58V2.lean`, `PoolDoubleSpendPreserve58.lean`, `PoolDoubleSpendSeq58V3.lean`, `PoolDoubleSpendSeq4.lean`, `PoolDoubleSpendNonVacuity5.lean`) over `RuntimeFaithful32` / `RuntimeFaithfulPool32` + `transferLamportsPoolFnV2`, removing the SPL-only restriction on `terminal_root_preserves_occupied_marker32` (`PoolDoubleSpendPreserve58.lean:2099`) so both SPL Token and Native SOL terminals (PrivateTransfer, Withdrawal, with or without fee) are covered uniformly. Zero code uses of `RuntimeFaithful31` remain in `proofs/sequence-invariants/`, and **zero** files in `build/proofs/selection/SELECTION-RELEASE-20261208.tsv` were modified.
  2. **Task 2 — Complete Rust account-write audit for `deposit`, `checkpoint`, `initialize`, and `terminal`**:
     - Audited every non-test account-mutating call (`try_borrow_mut_data`, `try_borrow_mut_lamports`, `write_account_data_v1`, `transfer_lamports_v1`, `invoke*`, `realloc`) across `programs/aspis-pool/src/`. **Result: ZERO unlogged account writes in `deposit`, `checkpoint`, or `initialize`.** The only unlogged writes in `Combined30` were the two native-SOL `transfer_lamports_v1` calls in `terminal`, now fixed in `Combined32`.
     - Note: `processor::process_instruction` also calls `program::set_return_data(&[])` (`processor.rs:1258,:1279`), which writes to Solana's instruction return-data buffer (not to any account's owner, data, or lamports in `PhysicalAccountState`), and `vault.rs:1068` (`write_token_amount_for_test`) is `#[cfg(test)]` only.

| Handler (Rust function) | Account writes in Rust (`file:line`) | Mechanism | Logged in `Combined32` / `FaithfulLogs6`? |
|---|---|---|---|
| **`deposit`** (`process_pair_forest_deposit_with_runtime_v1`, `pair_forest.rs:1196`) | PDA creation of writable root page (`prepare_deposit_writable_page_v1` via `PoolCpiRuntimeV1`) | `runtime.invoke_signed*` | **YES** (`depositTrace` / `depositTrace32`) |
| **`deposit`** (SPL arm, `pair_forest.rs:1394`) | SPL Token `transfer_checked` user → vault | `runtime.invoke_copy_two_v1` | **YES** (`depositTrace` / `depositTrace32`) |
| **`deposit`** (Native arm, `pair_forest.rs:1410`) | System Program `transfer` user → native vault | `runtime.invoke_copy_two_v1` | **YES** (`depositTrace` / `depositTrace32`) |
| **`deposit`** (`write_deposit_accounts_v1`, `pair_forest.rs:1465,:1582,:1589,:1598,:1605`) | 1 lane write + 1 or 2 root-page writes | `account_write::write_account_data_v1` | **YES** (`depositWrites` / `rootWrites`) |
| **`checkpoint`** (`process_pair_forest_checkpoint_with_runtime_v1`, `pair_forest.rs:4333`) | PDA creation of checkpoint account (`create_checkpoint_account_if_needed_v1`) | `runtime.invoke_signed*` | **YES** (`checkpointTrace` / `checkpointTrace32`) |
| **`checkpoint`** (`write_checkpoint_accounts_v1`, `pair_forest.rs:4451,:4460`) | Checkpoint write (192 B, idx 9) + master write (384 B, idx 0) | `account_write::write_account_data_v1` | **YES** (`checkpointWrites`) |
| **`initialize`** (`process_pair_forest_initialize_with_runtime_v1` & `_native_`, `pair_forest.rs:3486,:3540`) | Master, 8 lane PDAs, and vault PDA creations (+ SPL Token `initialize_account3` on SPL arm) | `runtime.invoke*` / `invoke_signed*` | **YES** (`initializeTrace` / `initializeTrace32`) |
| **`initialize`** (`write_initialize_accounts_v1`, `pair_forest.rs:4169-4241`) | 9 direct writes: master (384 B) + 8 lanes (768 B each) | `account_write::write_account_data_v1` | **YES** (`initializeWrites`) |
| **`terminal`** (`process_pair_forest_terminal_v1`, `pair_forest.rs:3285`) | Marker creation + root-page creation (`prepare_terminal_marker_v1`) | `runtime.invoke*` / `invoke_signed*` | **YES** (`prepareTrace32`) |
| **`terminal`** (verifier CPI) | Verifier CPI (`verifier_dispatch`) | `invoke_for_return_data_v1` | **YES** (`verifyTrace32`) |
| **`terminal`** (`write_terminal_accounts_v1`, `pair_forest.rs:2937,:2950`) | Lane/root-page/marker writes | `account_write::write_account_data_v1` | **YES** (`terminalWrites32`) |
| **`terminal`** (SPL withdrawal / fee, `pair_forest.rs:3268`) | SPL Token `transfer_checked` vault → dest / payout | `runtime.invoke_signed_copy_two_v1` | **YES** (`settleTrace32` / `feeTrace32`) |
| **`terminal`** (Native withdrawal / fee, `pair_forest.rs:3169,:3279`) | Direct lamport transfer vault → dest / payout | `account_write::transfer_lamports_v1` | **FIXED IN PASS 6** — logged as `Entry32.TRANSFER_LAMPORTS` in `settleTrace32` / `feeTrace32`, folded by adopted `transferLamportsPoolFnV2` |

  3. **Task 3 — Real 4-way entrypoint dispatch replacing `PoolRootSource4`, covering `initialize` (`AS8I`) (`PoolDispatchAndInit6.lean`, `PoolDoubleSpendPreserve58.lean`, `PoolDoubleSpendSeq4.lean`)**:
     - **Eliminated `PoolRootSource4`** completely and replaced it with **`PoolRootEntrypoint6`** (`PoolDoubleSpendSeq4.lean:792`), which assumes ONLY that the real Pool entrypoint succeeded (`processor.process_instruction pool infos ix.data.slice = .ok (.Ok ())`) and obeyed unified `RuntimeFaithfulPool32` (plus per-root adopted `EntryOwner8`, `EntryData`, `EntryLamports`, `Rent.get`-guarded `TerminalCreationCopyVisible`, and terminal-guarded `hMaster`).
     - Proved **`dispatchTrace32_cases`** (`PoolDispatchAndInit6.lean:133`), **`processTrace32_cases`** (`:260`), and **`process_instruction_dispatch_faithful`** (`:318`) directly from the real `processor.process_instruction` and `processor.dispatch_pool_instruction_v1`, proving exhaustively that every succeeding top-level Pool instruction ran one of the 4 real handlers: `AS8I` (`initialize`, SPL or Native), `AS8C` (`checkpoint`), `AS8D` (`deposit`, SPL or Native), or `ASQ8` (`terminal`, SPL or Native, PrivateTransfer or Withdrawal, with or without fee), and deriving per-handler `FaithfulLogs6` / `RuntimeFaithful32` from `RuntimeFaithfulPool32`.
     - Included **`initialize` (`AS8I`, both SPL and Native)** in the double-spend invariant:
       - `initialize_load_terminal_ne` (`PoolDispatchAndInit6.lean:563`) and `initialize_rootNullifier_none` (`PoolDoubleSpendSeq4.lean:166`): `initialize` instruction byte 5 is `8#u8`, which `transition_kind` rejects, so `initialize` can never satisfy `load_terminal_inputs_v1` and emits `rootNullifier = none`.
       - `initialize_cpis_foreign` and **`initialize_root_preserves_occupied_marker`** (`PoolDoubleSpendPreserve58.lean:2567`): proves that all System/Token CPIs in `create_initialize_accounts_v1` and `create_native_initialize_accounts_v1` are foreign (`≠ pool`) and all 9 direct `write_initialize_accounts_v1` writes are master (384 B) or lane (768 B) — never marker-sized (240 B) — so `initialize` preserves every `OccupiedMarker` on both SPL and Native paths.
     - **Honest 0-arg syscall modeling note**: In the frozen `AspisX2` extraction, `processor.runtime_stack_height_v1`, `solana_clock.Clock.get`, and `solana_rent.Rent.get` are 0-argument Lean constants. Invoking `processor.process_instruction` fixes `runtime_stack_height_v1 = .ok top` and one `(Clock, Rent)` pair per Lean environment. This is 100% consistent with `NestedPoolGate` on all sequences where non-Pool roots contain no nested Pool CPIs (where `NestedPoolGate` holds vacuously), on all multi-root / multi-transaction sequences within a single slot, and on failed transactions (as mechanically witnessed by `PoolDoubleSpendNonVacuity5.lean`). To model varying `Clock.slot` across slots or combine a top-level Pool call and a nested Pool CPI in the same Lean environment would require parameterizing those 0-arg syscalls in a future `AspisX2` re-extraction (which is outside frozen `main 61abe449c8f`).
  4. **Task 4 — Non-vacuity preserved + Native-SOL terminal withdrawal witness added (`PoolDoubleSpendNonVacuity5.lean`)**:
     - Kept ALL Pass 5 non-vacuity and consistency theorems working under the Pass 6 signatures (`processor.process_instruction`, `RuntimeFaithfulPool32`, `PoolRootEntrypoint6`, `EntryLamports`, `concreteTransferLamportsPost` + `transferLamportsPoolFnV2_satisfier`): `pool_sequence_no_double_spend_nonvacuous` (`:436`), `pool_sequence_no_double_spend_nonvacuous_any` (`:584`), `same_tx_double_spend_aborts_nonvacuous` (`:989`), `carried_borrow_changing_state_consistent` (`:1086`), `pool_sequence_no_double_spend_instantiated` (`:1152`), and `same_tx_double_spend_aborts_instantiated` (`:1286`).
     - Added **`pool_sequence_no_double_spend_nonvacuous_native`** (`:878`) and **`pool_sequence_no_double_spend_instantiated_native`** (`:1212`): exhibits concrete runtime interpretations (using adopted `transferLamportsPoolFnV2` via `concreteTransferLamportsPost`) and a concrete 1-transaction, 1-root native-SOL terminal withdrawal sequence `ts = [t]` satisfying **EVERY** hypothesis of `pool_sequence_no_double_spend` — with **`Entry32.TRANSFER_LAMPORTS va da wplan.amount (.Ok ()) ∈ log`** AND **`committedNullifiers pool ts = [n] ≠ []`** — and directly instantiates `pool_sequence_no_double_spend` on that native-SOL witness.

### Full Verbatim Headline Statements — Pass 6 (Zero Elisions)

#### 1. `AspisSequenceInvariants.PoolSeq4.PoolRootEntrypoint6` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:792-818`)
```lean
inductive PoolRootEntrypoint6
    (pool master : solana_pubkey.Pubkey)
    (cellBytes : PoolCellBytes)
    (cellLamports : PoolCellLamports)
    (createExecute : SignedCopyOneSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (e : Execution21) : Prop where
  | mk (ix : solana_instruction.Instruction)
      (infos : Slice solana_account_info.AccountInfo)
      (sg : List solana_pubkey.Pubkey) (b a : PhysicalAccountState) (ok : Bool) (body : Execution21)
      (hEq : e = .call ix infos sg b a ok body)
      (hProg : ix.program_id = pool)
      (hEO : EntryOwner8 infos e.pre)
      (hED : AspisContracts.EntryData cellBytes infos e)
      (hEL : AspisContracts.EntryLamports cellLamports infos e)
      (hCreateVis : ∀ rent,
        solana_rent.Rent.Insts.Solana_sysvarSysvar.get = .ok (.Ok rent) →
        TerminalCreationCopyVisible createExecute u s v w e.pre pool infos ix.data.slice rent ())
      (hMaster :
        (∃ inputs, pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs)) →
        ∀ mAcc, Slice.index_usize infos 0#usize = .ok mAcc → mAcc.key = master)
      (hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ()))
      (hFaith : AspisContracts.RuntimeFaithfulPool32 pool infos ix.data.slice
        u s v w lamportPost e) :
      PoolRootEntrypoint6 pool master cellBytes cellLamports createExecute u s v w lamportPost e
```

#### 2. `AspisSequenceInvariants.PoolSeq4.pool_sequence_no_double_spend` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:1090-1159`)
```lean
theorem pool_sequence_no_double_spend
    (pool master token system : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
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
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hClasses : ∀ t ∈ ts, TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t) :
    (committedNullifiers pool ts).Nodup ∧
    AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master)
      (committedNullifiers pool ts) after ∧
    (∀ n ∈ committedNullifiers pool ts,
      ∃ t ∈ ts, t.1.committed = true ∧
        ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
          Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
          ix.program_id = pool ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
            (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
              inputs.request = .ok (.Ok reqBytes) →
            sReq.val = reqBytes.val →
            AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
              sReq = .ok (.Ok rv) →
            (match rv.«public» with
             | .PrivateTransfer p => p.nullifier
             | .Withdrawal p => p.nullifier) = n)
```

#### 3. `AspisSequenceInvariants.PoolSeq4.same_tx_double_spend_aborts` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:1256-1301`)
```lean
theorem same_tx_double_spend_aborts
    (pool master token system : solana_pubkey.Pubkey)
    (t : ObservedTransaction13)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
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
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (lamportPost : AspisRefine.NativeSol.TransferLamportsPostState)
    (lamportBoundary : AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2 lamportPost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (cellLamports : PoolCellLamports)
    (hLamportsCarried : PoolLamportsCarried cellLamports)
    (hClass : TxClassDS4 pool master cellBytes cellLamports createExecute
      unsigned signed verifier writePost lamportPost t)
    (hDup : ¬ (txNullifiers pool t).Nodup) :
    t.1.committed = false ∧
    (∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k)
```

### Before / After Comparison (Pass 5 `7c2da134a05` → Pass 6)

| Component / Hypothesis | Before (Pass 5, `7c2da134a05`) | After (Pass 6) |
|---|---|---|
| **Logged runtime & fold** | `Combined30.run` + `Faithful31.fold`: omitted `account_write::transfer_lamports_v1` in native withdrawal & native fee (`pair_forest.rs:3169,:3279`) | `Combined32.run32` + `processTrace32` + `Faithful32.fold32` (`PoolCombinedNative32.lean`): logs `.TRANSFER_LAMPORTS` and interprets it via **already adopted** `AccountWriteBoundary.transferLamportsPoolFnV2`. |
| **Terminal & Pool faithfulness row** | Unadopted `RuntimeFaithful31` (terminal, **FALSE on native SOL**) + per-handler `FaithfulLogs6` (deposit/checkpoint) | Single unified unadopted **`RuntimeFaithfulPool32`** over `processTrace32`/`fold32` (and terminal **`RuntimeFaithful32`** over `run32`/`fold32`, **TRUE on both SPL and Native SOL**, witnessed by `native_terminal_withdrawal_run32_has_lamport_entry` & `native_terminal_fee_run32_has_lamport_entry`). |
| **Top-level Pool root dispatch** | Unadopted `PoolRootSource4` (3-constructor assumption: `checkpoint` \| `deposit` \| `terminal`; omitted `initialize` `AS8I` and bypassed `processor.process_instruction`) | **ELIMINATED `PoolRootSource4`**. Replaced by **`PoolRootEntrypoint6`** (`processor.process_instruction pool infos ix.data.slice = .ok (.Ok ())`) + **`process_instruction_dispatch_faithful`** (`PoolDispatchAndInit6.lean`), proving 4-way dispatch into `initialize` (`AS8I`), `checkpoint` (`AS8C`), `deposit` (`AS8D`), and `terminal` (`ASQ8`). |
| **Asset & handler coverage** | SPL Token only (`terminal_spl_root_preserves_occupied_marker`); silent on `initialize` (`AS8I`) and native-SOL terminals | **BOTH SPL Token and Native SOL** across **ALL 4 Pool handlers** (`initialize`, `checkpoint`, `deposit`, `terminal` with PrivateTransfer/Withdrawal and with/without fee). |
| **Lamport read/write contracts** | Not threaded (SPL-only) | Already adopted **`AccountWriteBoundary.transferLamportsPoolFnV2`** + **`PoolLamportsCarried`** + per-root adopted **`EntryLamports`** (`PoolNativeLamportBounds32.lean`). |
| **Non-vacuity witnesses** | SPL-only terminal witnesses (`created = none` and `created = some sz`) + same-tx abort + changing-state borrow | All Pass 5 witnesses preserved + **Native-SOL terminal withdrawal witness** (`pool_sequence_no_double_spend_nonvacuous_native`, `pool_sequence_no_double_spend_instantiated_native`) proving `.TRANSFER_LAMPORTS ∈ log` and `committedNullifiers = [n] ≠ []`. |

### Remaining Unadopted Rows in `pool_sequence_no_double_spend` / `same_tx_double_spend_aborts`

Eliminating `PoolRootSource4` and subsuming `RuntimeFaithful31` + per-handler `FaithfulLogs6` into `RuntimeFaithfulPool32` leaves **3 unadopted runtime/refinement rows** (plus 1 cross-program Rust/Lean codec bridge already proved on `archive wip/e2e`):

1. **`AspisContracts.RuntimeFaithfulPool32`** (`proofs/sequence-invariants/PoolCombinedNative32.lean:940`; terminal projection `AspisContracts.RuntimeFaithful32` at `:925`, replacing `RuntimeFaithful31` and per-handler `FaithfulLogs6`):
   This row states that whenever a top-level call to the Pool program (`processor.process_instruction`) succeeds on-chain, the physical account state after the call (`e.post`) equals the result of folding our sequential effect interpreter (`fold32`) over the complete `processTrace32` log of every CPI (`invoke`, `invoke_signed`, verifier `invoke_for_return_data_v1`), every direct account-byte write (`write_account_data_v1`), and every direct lamport transfer (`transfer_lamports_v1`) executed by the Lean model of `process_instruction` starting from `e.pre`. **Is this a fact about Solana's runtime?** *Partially (hybrid runtime + compilation/refinement fact).* The statement that Solana's runtime executes CPIs, in-place account-data writes, and lamport debits/credits sequentially in program order and commits their net effect to the post-instruction account state with no hidden extra account mutations is a fact about Solana's runtime execution model; the statement that the deployed SBF binary executes the exact same sequence of CPIs, data writes, and lamport transfers as the Aeneas-extracted Lean trace `processTrace32` (with no unmodeled side effects) is a Rust-to-SBF / Aeneas-extraction refinement claim rather than a property of Solana's runtime alone.

2. **Top-level Pool entrypoint outcome agreement (`hProc : processor.process_instruction pool infos ix.data.slice = .ok (.Ok ())` inside `PoolRootEntrypoint6`, `proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:815`)**:
   This premise states that whenever a top-level Pool instruction in a committed transaction succeeds on-chain, running the Aeneas-extracted Lean entrypoint `AspisX2.processor.process_instruction` on the same program ID, entry `AccountInfo` slice, and instruction bytes returns `.ok (.Ok ())` rather than returning an error or diverging. **Is this a fact about Solana's runtime?** *No (compilation / extraction refinement fact).* Solana's runtime only guarantees that a committed transaction's top-level instructions returned success from the deployed SBF bytecode; knowing that the SBF bytecode's success implies `Ok(())` of the Lean translation `AspisX2.processor.process_instruction` is the soundness bridge between the compiled BPF binary, the Rust source, and the Charon/Aeneas Lean extraction.

3. **`AspisContracts.RuntimePoolNestedOutcome15`** (`contracts/RuntimePoolNestedOutcome15.lean:24`, inside `NestedPoolGate` in `RootClassDS4.nonPoolRoot`):
   This row states that whenever any non-Pool program invokes the Pool program via a nested CPI (below top level, where `runtime_stack_height_v1` yields a stack height strictly greater than `TRANSACTION_LEVEL_STACK_HEIGHT`), the Solana runtime records that nested Pool call as failed (`success = false`) in accordance with `require_transaction_level_invocation_v1` returning `Err CpiInvocationForbidden`, which in turn prevents any committed transaction (`AllCallsSucceeded`) from containing a nested Pool CPI. **Is this a fact about Solana's runtime?** *Partially (hybrid runtime + compilation/refinement fact).* That Solana's runtime increments the CPI stack height above `TRANSACTION_LEVEL_STACK_HEIGHT` on every CPI invocation and surfaces that height through the `sol_get_stack_height` syscall (and aborts/propagates failure when the callee returns a non-zero error code) is a fact about Solana's runtime; that the deployed Pool SBF binary faithfully executes `require_transaction_level_invocation_v1` before any state mutation and returns the error to the runtime is a compilation/refinement fact about the Pool binary.

4. *(Non-runtime cross-program bridge)* **`PoolVerifierCodecBridge`** (`hCodecBridge`, `proofs/sequence-invariants/PoolDoubleSpendSeq58V3.lean` / `PoolDoubleSpendSeq4.lean:1101`):
   This premise states that encoding a 388-byte `PoolV1PairForestTerminalRequestV1` using the Pool crate's `AspisX2` encoder and decoding those exact bytes using the Verifier crate's `AspisX1` decoder yields the same public payment payload and nullifier. **Is this a fact about Solana's runtime?** *No.* It is a pure mathematical byte-serialization identity between two Rust crates (`aspis-pool` and `aspis-verifier`) that is already proved in Lean on `archive wip/e2e` (`E2ERequestCodecBridge.pool_encode_verifier_decode_eq`), and is only carried as a parameter here because the `AspisX1` and `AspisX2` modules on `main 61abe449c8f` are frozen.

### Exact `#print axioms` Audit — Pass 6 (Zero `sorryAx`, Zero `native_decide`, Zero New Axioms)
All 29 audited declarations across all 10 Pass 6 modules depend ONLY on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) plus existing frozen `AspisX2`/`AspisX1` opaque SDK/runtime constants (0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `Lean.trustCompiler`):
- `PoolCombinedNative32`: `run32_simulation` (std 3 + 53), `native_terminal_withdrawal_run32_has_lamport_entry` (std 3 + 53), `native_terminal_fee_run32_has_lamport_entry` (std 3 + 53), `processTrace32_simulation` (std 3 + 76), `satisfier32` (std 3 + 53), `pool_satisfier32` (std 3 + 76).
- `PoolNativeLamportBounds32`: `lamport_step_effects` (std 3 + 4).
- `PoolCarriedBorrow`: `full_fold_marker_carried` (std 3 + 60), `root_marker_size_carried` (std 3 + 60).
- `PoolDoubleSpendSeq58V2`: `pool_sequence_no_double_spend_fee58_v2` (std 3 + 76).
- `PoolDoubleSpendPreserve58`: `initialize_root_preserves_occupied_marker` (std 3 + 72), `terminal_root_preserves_occupied_marker32` (std 3 + 63), `hPoolPreserve_discharged` (std 3 + 75).
- `PoolDoubleSpendSeq58V3`: `pool_sequence_no_double_spend_fee58_v3` (std 3 + 77).
- `PoolDispatchAndInit6`: `dispatchTrace32_cases` (std 3 + 74), `processTrace32_cases` (std 3 + 76), `process_instruction_dispatch_faithful` (std 3 + 76), `initialize_load_terminal_ne` (std 3 + 36).
- `DoubleSpendInductionMulti`: `roots_occupied_and_nodup`, `sequence_multi_occupied_and_nodup`, `no_double_spend_multi`, `same_tx_duplicate_nullifier_not_committed` (`[propext, Quot.sound]`, 0 opaques).
- `PoolDoubleSpendSeq4`: `initialize_rootNullifier_none` (std 3 + 43), `pool_sequence_no_double_spend` (std 3 + 77), `same_tx_double_spend_aborts` (std 3 + 76).
- `PoolDoubleSpendNonVacuity5`: `pool_sequence_no_double_spend_nonvacuous` (std 3 + 77), `pool_sequence_no_double_spend_nonvacuous_any` (std 3 + 77), `pool_sequence_no_double_spend_nonvacuous_native` (std 3 + 77), `same_tx_double_spend_aborts_nonvacuous` (std 3 + 76), `carried_borrow_changing_state_consistent` (std 3 + 6), `pool_sequence_no_double_spend_instantiated` (std 3 + 77), `pool_sequence_no_double_spend_instantiated_native` (std 3 + 77), `same_tx_double_spend_aborts_instantiated` (std 3 + 76).

### Compile Receipts — Pass 6 (`BUILD_USER@BUILD_HOST`, `OFFLOADS/codex-ds-inv6-20261209`, `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0-rc2`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, base rev `7c2da134a05`)
| Module | Exit | Wall | Peak RSS | Swap | Source SHA-256 (prefix) |
|---|---:|---:|---:|---:|---|
| `PoolCombinedNative32` | 0 | 5.54s | 4,671,824 KiB (4.46 GiB) | 0 | `31a003c85bda` |
| `PoolNativeLamportBounds32` | 0 | 3.40s | 4,639,072 KiB (4.42 GiB) | 0 | `c1de2903354c` |
| `PoolCarriedBorrow` | 0 | 9.59s | 4,655,352 KiB (4.44 GiB) | 0 | `b8d73cf5490c` |
| `PoolDoubleSpendSeq58V2` | 0 | 7.78s | 4,885,508 KiB (4.66 GiB) | 0 | `558ff1357107` |
| `PoolDoubleSpendPreserve58` | 0 | 53.36s | 5,633,840 KiB (5.37 GiB) | 0 | `a6da4c5a5316` |
| `PoolDoubleSpendSeq58V3` | 0 | 4.90s | 4,864,588 KiB (4.64 GiB) | 0 | `a136aed1c114` |
| `PoolDispatchAndInit6` | 0 | 3.02s | 4,836,088 KiB (4.61 GiB) | 0 | `ff9ee4ce6481` |
| `DoubleSpendInductionMulti` | 0 | 0.44s | 475,016 KiB (0.45 GiB) | 0 | `cec4b9fb1a0a` |
| `PoolDoubleSpendSeq4` | 0 | 5.87s | 4,874,572 KiB (4.65 GiB) | 0 | `6d379e000d38` |
| `PoolDoubleSpendNonVacuity5` | 0 | 6.35s | 4,886,044 KiB (4.66 GiB) | 0 | `6717b7476001` |

---

## Fifth pass (gm-dsinv5)
- **VERDICT**: **REPAIRED & PROVED NON-VACUOUS (`NONVACUOUS=YES`)**. Eliminated the fatal `hRootBorrow` all-states vacuity/inconsistency defect everywhere (`PoolDoubleSpendSeq4.lean`, `PoolDoubleSpendSeq58V2.lean`, `PoolDoubleSpendPreserve58.lean`, `PoolDoubleSpendSeq58V3.lean`) by replacing it with the owner-adopted custody-lane borrow contract pair **`AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried` + per-root `AspisContracts.EntryData`** (new helper module `proofs/sequence-invariants/PoolCarriedBorrow.lean`, zero new runtime contracts, zero edits to frozen `SELECTION-RELEASE-20261208.tsv` modules). Every borrow read across all 4 Pool handlers (`initialize`, `checkpoint`, `deposit`, `terminal`) is on an `AccountInfo` directly indexed from `accounts` prior to mutating that account, so the adopted pair expresses every needed read.
- **Additional all-states quantifier defects found and fixed during mandatory audit**:
  1. **`createVisible : copyOneState createExecute signed`**: quantified over all `before : PhysicalAccountState`, which directly clashed with `ownerRow : PoolCpiOwnerWriteRow` on any non-Pool `invoke_signed_copy_v1` call (instantiating both at two Pool-owned `before₁, before₂` of data lengths 0 and 1 forced `0 = 1 → False`, silently making the entire fresh-marker-creation branch `created = some sz` unsatisfiable). Replaced by per-root `TerminalCreationCopyVisible` inside `PoolRootSource4.terminal` (`PoolCarriedBorrow.lean:148`, proved strictly weaker than adopted `copyOneState` via `TerminalCreationCopyVisible.of_copyOneState`, `:175`, zero new runtime contracts) and dropped completely from `V2`/`Preserve58`/`V3` (whose `WithdrawAntecedent18w`/`FeeAntecedent19w` already operate on pre-allocated markers `created = none`).
  2. **`hTerminalFaithful` and `hDepositFaithful` in `PoolDoubleSpendSeq58V2`, `PoolDoubleSpendPreserve58`, and `PoolDoubleSpendSeq58V3`**: quantified over all `Execution21` roots (`∀ accounts data ... root, RuntimeFaithful31 ... root` / `FaithfulLogs6 ... root`), forcing `run` and `depositTrace` to never succeed. Replaced by reached-root-scoped `TerminalFaithfulTxFee58` (`Preserve58:1931`) and `DepositFaithfulTx49` (`Preserve58:1943`). (`PoolDoubleSpendSeq4` already scoped faithfulness per-root inside `PoolRootSource4`.)
- **Mandatory Lean Non-Vacuity (`proofs/sequence-invariants/PoolDoubleSpendNonVacuity5.lean`)**:
  - `pool_sequence_no_double_spend_nonvacuous` (`:392`) and `pool_sequence_no_double_spend_nonvacuous_any` (`:529`): exhibit concrete constructive runtime interpretations (`createExecute`, `unsigned`, `signed`, `VerifierAccepts`, `response`, `verifier`, `execute`, `writePost`) and a concrete 1-transaction, 1-root sequence `ts = [t]` satisfying **EVERY** hypothesis of `pool_sequence_no_double_spend` — including `Transactions13`, `ownerRow`, `writeBoundary`, `writeFrame`, all CPI frame laws, `EntryOwner8`, `EntryData`, `TerminalCreationCopyVisible`, `RuntimeFaithful31`, and `TxClassDS4` — on BOTH `created = none` (pre-allocated marker) AND `created = some sz` (fresh marker creation via System `create_account_with_seed` / `assign_with_seed`), with **`committedNullifiers pool ts = [n] ≠ []`**.
  - `same_tx_double_spend_aborts_nonvacuous` (`:800`): exhibits concrete runtime interpretations and a 2-root transaction `t` satisfying **EVERY** hypothesis of `same_tx_double_spend_aborts`, including `TxClassDS4` and `¬ (txNullifiers pool t).Nodup` (`txNullifiers pool t = [n, n]`), proving the repaired hypotheses are consistent (Pass 4 had `hRootBorrow ∧ hDup ⊢ False`).
  - `carried_borrow_changing_state_consistent` (`:889`): directly witnesses that `PoolBorrowCarried` + per-root `EntryData` supports two threaded roots whose borrowed account data changes at the same key (`(r1.pre k).copied_data.deref ≠ (r2.pre k).copied_data.deref`), while simultaneously refuting Pass 4's `hRootBorrow` from any single successful `try_borrow_data` + `deref`.
  - `pool_sequence_no_double_spend_instantiated` (`:957`) and `same_tx_double_spend_aborts_instantiated` (`:1014`): directly apply both headline theorems to their witnesses, mechanically typechecking every binder.
  - **Honest scope note on non-vacuity preconditions**: Because Solana SDK functions (`try_borrow_data`, `Pubkey.eq`, `write_account_data_v1`, `system_program.id`, `create_account_with_seed`, etc.) are opaque axioms in `AspisX2`, no Lean proof can evaluate a concrete `process_pair_forest_terminal_v1` call to `.ok (.Ok (), rtOut)` unconditionally without assuming the SDK's return equations. Consistent with the custody lane's relative satisfier standard (`AspisDepositSatisfier10`, `AspisWithdrawJointWitness25`), our witnesses prove full satisfiability of **ALL** runtime/state/class/faithfulness hypotheses (including unadopted `RuntimeFaithful31` and `PoolRootSource4`) **relative to** the deployment constants, pure SDK/codec models, adopted `PoolBorrowCarried`, and one successful `process_pair_forest_terminal_v1` (or `load_terminal_inputs_v1`) source equation (plus System builder marker-writability on the `created = some sz` branch).

### Full Verbatim Headline Statements (Zero Elisions)

#### 1. `AspisSequenceInvariants.PoolSeq4.pool_sequence_no_double_spend` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:968-1032`)
```lean
theorem pool_sequence_no_double_spend
    (pool master token system : solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13)
    (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (hCodecBridge : PoolVerifierCodecBridge)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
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
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hClasses : ∀ t ∈ ts, TxClassDS4 pool master cellBytes createExecute unsigned signed verifier writePost t) :
    (committedNullifiers pool ts).Nodup ∧
    AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master)
      (committedNullifiers pool ts) after ∧
    (∀ n ∈ committedNullifiers pool ts,
      ∃ t ∈ ts, t.1.committed = true ∧
        ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
          Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧
          ix.program_id = pool ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8)
            (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1
              inputs.request = .ok (.Ok reqBytes) →
            sReq.val = reqBytes.val →
            AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1
              sReq = .ok (.Ok rv) →
            (match rv.«public» with
             | .PrivateTransfer p => p.nullifier
             | .Withdrawal p => p.nullifier) = n)
```

#### 2. `AspisSequenceInvariants.PoolSeq4.same_tx_double_spend_aborts` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:1163-1203`)
```lean
theorem same_tx_double_spend_aborts
    (pool master token system : solana_pubkey.Pubkey)
    (t : ObservedTransaction13)
    (systemId : solana_sdk_ids.system_program.id = .ok system)
    (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
    (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
    (hPoolNeTok : pool ≠ token)
    (eqRow : AspisContracts.SdkTypeModels.poolPubkeyEq)
    (bytesRow : AspisContracts.SdkTypeModels.poolPubkeyBytes)
    (clone : AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone)
    (metas : AspisContracts.SdkInstructionBuilders.poolAccountMeta)
    (builders : SystemBuilders12)
    (createExecute : SignedCopyOneSemantics)
    (createBoundary : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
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
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    (cellBytes : PoolCellBytes)
    (hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)
    (hClass : TxClassDS4 pool master cellBytes createExecute unsigned signed verifier writePost t)
    (hDup : ¬ (txNullifiers pool t).Nodup) :
    t.1.committed = false ∧
    (∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k)
```

#### 3. Supporting Per-Root Definitions (`PoolCarriedBorrow.lean:148-173`, `PoolDoubleSpendSeq4.lean:759-862`)
- `TerminalCreationCopyVisible` (`PoolCarriedBorrow.lean:148-173`):
```lean
def TerminalCreationCopyVisible
    (execute : SignedCopyOneSemantics)
    (unsigned : InvocationPostState) (signed : SignedInvocationPostState)
    (verifier : InvocationPostState) (writePost : WriteDataPostState)
    (before : PhysicalAccountState)
    (program : solana_pubkey.Pubkey) (accounts : Slice solana_account_info.AccountInfo)
    (data : Slice U8) (rent : solana_rent.Rent)
    (runtime : processor.SolanaPoolCpiRuntimeV1) : Prop :=
  ∀ (inputs : pair_forest.TerminalInputsV1)
    (layout : pair_forest.PairForestSpendLayoutV1)
    (ready : nullifier.PlannedPairForestNullifierMarkerV1)
    (plan feePlan : Option pair_forest.TerminalWithdrawalPlanV1)
    (n : Usize) (r1 : processor.SolanaPoolCpiRuntimeV1)
    (pre initCalls : List (CallRecord processor.SolanaPoolCpiRuntimeV1))
    (rIn rOut : processor.SolanaPoolCpiRuntimeV1)
    (ix : solana_instruction.Instruction) (infos : Slice solana_account_info.AccountInfo)
    (seeds : Slice (Slice (Slice U8))) (index : Usize)
    (copy : account_write.AccountCopyV1) (account : solana_account_info.AccountInfo),
    pair_forest.load_terminal_inputs_v1 program accounts data = .ok (.Ok inputs) →
    pair_forest.prepare_terminal_marker_v1 (logged solana) program accounts inputs rent (runtime, []) =
      .ok (.Ok (layout, ready, plan, feePlan, some n), (r1, pre)) →
    pre = initCalls ++ [.invoke_signed_copy_v1 rIn rOut ix infos seeds index (.Ok copy)] →
    execute ix infos seeds index = .ok (.Ok copy) →
    Slice.index_usize infos index = .ok account →
    signed ix infos seeds
      (fold unsigned signed verifier writePost before (initCalls.map Entry.pool)) account.key = copy
```
- `PoolRootSource4` (`PoolDoubleSpendSeq4.lean:759-808`): takes `(pool master : solana_pubkey.Pubkey) (cellBytes : PoolCellBytes) (createExecute : SignedCopyOneSemantics) (u : InvocationPostState) (s : SignedInvocationPostState) (v : InvocationPostState) (w : WriteDataPostState) (e : Execution21)`, carrying per-root `(hED : AspisContracts.EntryData cellBytes infos e)` on all 3 constructors (`checkpoint`, `deposit`, `terminal`) and `(hCreateVis : TerminalCreationCopyVisible createExecute u s v w e.pre pool infos ix.data.slice rent rt)` on `terminal`. `RootClassDS4` (`:815-832`) and `TxClassDS4` (`:844-862`) thread `(cellBytes : PoolCellBytes) (createExecute : SignedCopyOneSemantics)`.

#### 4. Non-Vacuity & Consistency Statements (`proofs/sequence-invariants/PoolDoubleSpendNonVacuity5.lean`)
- `pool_sequence_no_double_spend_nonvacuous` (`:392-448`): given deployment constants (`systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok`), `hCodecBridge`, pure SDK rows (`eqRow`, `bytesRow`, `clone`, `metas`, `builders`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`), `(cellBytes : PoolCellBytes)`, `(hBorrowCarried : PoolBorrowCarried cellBytes)`, and one successful pre-allocated terminal call (`hProg`, `hMaster`, `hProc`, `hNoCreate`), proves `∃ ts before after createExecute unsigned signed VerifierAccepts response verifier execute writePost` satisfying ALL 12 runtime/state/class hypotheses of `pool_sequence_no_double_spend` with `(∃ n, PoolSeq4.committedNullifiers pool ts = [n]) ∧ PoolSeq4.committedNullifiers pool ts ≠ []`.
- `pool_sequence_no_double_spend_nonvacuous_any` (`:529-590`): drops `hNoCreate` and adds only System builder writability (`hMarkerWritableInCreate`, `hMarkerWritableInAssign`), proving the same full existential witness on **both** `created = none` and `created = some sz` (fresh marker creation).
- `same_tx_double_spend_aborts_nonvacuous` (`:800-847`): given deployment constants, pure SDK rows, `PoolBorrowCarried cellBytes`, and any successful `load_terminal_inputs_v1` + `nullifier` (`hProg`, `hLoad`, `hNull`), proves `∃ t createExecute unsigned signed VerifierAccepts response verifier execute writePost` satisfying ALL 12 runtime/class hypotheses of `same_tx_double_spend_aborts` with `txNullifiers pool t = [n, n] ∧ ¬ (txNullifiers pool t).Nodup`.
- `carried_borrow_changing_state_consistent` (`:889-913`): given `PoolBorrowCarried cellBytes` and two `AccountInfo`s `a1, a2` at the same key (`a1.key = a2.key`) borrowing distinct slices `s1 ≠ s2`, proves `(∃ st1 st2 st3 r1 r2, r1.post = r2.pre ∧ EntryData cellBytes [a1] r1 ∧ EntryData cellBytes [a2] r2 ∧ (r1.pre a1.key).copied_data.deref ≠ (r2.pre a1.key).copied_data.deref) ∧ ¬ (∀ root : Execution21, poolTryBorrowDataBytes (fun key => (root.pre key).copied_data.deref))`.
- `pool_sequence_no_double_spend_instantiated` (`:957-997`) & `same_tx_double_spend_aborts_instantiated` (`:1014-1042`): directly instantiate `PoolSeq4.pool_sequence_no_double_spend` and `PoolSeq4.same_tx_double_spend_aborts` on the witnesses above.

### Before / After Statements of Every Changed Hypothesis

| Hypothesis / Structure | Before (Pass 4, `042c49510bd`) | After (Pass 5, `e8c4a258c7c`) |
|---|---|---|
| **`hRootBorrow`** (`Seq4:998,:1189`) | `(hRootBorrow : ∀ root : Execution21, AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (root.pre key).copied_data.deref))` — **BROKEN** (forces every borrow to fail, `committedNullifiers = []`) | `(cellBytes : PoolCellBytes)` + `(hBorrowCarried : AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes)` at theorem top level + per-root `(hED : AspisContracts.EntryData cellBytes infos e)` on all 3 constructors of `PoolRootSource4` (`Seq4:773,:787,:801`). |
| **`hRootBorrow`** (`V2:786`, `Preserve58:1940,:2116`, `V3:730`) | Same global `∀ root : Execution21, poolTryBorrowDataBytes ...` | **DROPPED** from `V2`, `Preserve58`, `V3` (every `WithdrawAntecedent18w`, `FeeAntecedent19w`, and `Tx49` deposit antecedent already carries `PoolBorrowCarried cells ∧ EntryData cells ... root`). |
| **`createVisible`** (`Seq4:976,:1170`, `V2:770`, `Preserve58:2102`, `V3:714`) | `(createVisible : AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.copyOneState createExecute signed)` — quantified over all `before : PhysicalAccountState`, clashing with `ownerRow : PoolCpiOwnerWriteRow` on fresh marker creation (`created = some sz`) | Moved per-root into `PoolRootSource4.terminal` (`Seq4:802`) as `(hCreateVis : TerminalCreationCopyVisible createExecute u s v w e.pre pool infos ix.data.slice rent rt)` (strictly weaker than adopted `copyOneState`; zero new contracts). **DROPPED** completely from `V2`, `Preserve58`, `V3` (`created = none`). |
| **`CheckpointPoolSource58`** (`Preserve58:1904`) | `EntryOwner8 accounts r.1.pre ∧ poolTryBorrowDataBytes (fun k => (r.1.pre k).copied_data.deref) ∧ ...` | `EntryOwner8 accounts r.1.pre ∧ PoolBorrowCarried cellBytes ∧ EntryData cellBytes accounts r.1 ∧ ...` (`Preserve58:1912-1914`). |
| **`hTerminalFaithful` & `hDepositFaithful`** (`V2:787`, `Preserve58:1941,:2117`, `V3:731`) | `∀ accounts data slot rent runtime root, RuntimeFaithful31 ... root` and `∀ accounts data rent runtime root, FaithfulLogs6 ... root` — quantified over all `Execution21`, forcing `run`/`depositTrace` to fail | Replaced with reached-root-scoped `TerminalFaithfulTxFee58` (`Preserve58:1931`) and `DepositFaithfulTx49` (`Preserve58:1943`) (and matching scoped binder in `V2:816-824`). |

### All-States Quantifier Audit of Every Remaining Hypothesis in `pool_sequence_no_double_spend`

| Hypothesis | Quantifier shape | Safe / Consistent? | Evidence |
|---|---|---|---|
| `hBorrowCarried : PoolBorrowCarried cellBytes` + per-root `EntryData` | Quantifies over `account` (maps `account.data` via cell-keyed `cellBytes`, NOT state-keyed `before account.key`) | **Consistent** (supports changing state across roots) | `carried_borrow_changing_state_consistent` (`NonVacuity5:889`). |
| `hCreateVis : TerminalCreationCopyVisible` | Per-root fixed `e.pre`, fixed `infos`, fixed `initCalls` (no `∀ before`) | **Consistent** with `ownerRow` on both `created = none` and `created = some sz` | `pool_sequence_no_double_spend_nonvacuous_any` (`NonVacuity5:529`). |
| `writeBoundary : poolWriteData writePost` & `writeFrame : poolFrame12 writePost` | `∀ account start stop bytes before, ...` | **Constructively satisfiable** | `concreteWritePost_writeBoundary` & `concreteWritePost_writeFrame` (`NonVacuity5:80,:101`). |
| `unsignedFrame`, `signedFrame`, `createFrame`, `verifierFrame`, `frame`, `ownerRow : PoolCpiOwnerWriteRow` | `∀ ... before key, ...` | **Jointly satisfiable** (including with `TerminalCreationCopyVisible` on `created = some sz`) | Concrete `idInvokePost`, `idSignedPost`, and conditional creation-branch `signed` in `NonVacuity5:452,:681`. |
| `createBoundary`, `verifierBoundary`, `boundary` | Pure functional equations on `AccountInfo` / CPI stubs (no `PhysicalAccountState`) | **Constructively satisfiable** | `rfl` and `concrete_verifierBoundary` (`NonVacuity5:114`). |
| `eqRow`, `bytesRow`, `clone`, `metas`, `builders`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`, `hCodecBridge`, `systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok` | Pure SDK/codec/deployment models (no `PhysicalAccountState` or `Execution21`) | **Consistent** (standard adopted SDK/deployment models) | Passed straight through to non-vacuity witnesses without contradiction. |
| `hFaith : RuntimeFaithful31` / `FaithfulLogs6` | Scoped per-root to `e` inside `PoolRootSource4` (no `∀ root`) | **Consistent** (inhabited by `Faithful31.satisfier` for SPL terminals; still **UNADOPTED** and false on native-SOL `transfer_lamports_v1`) | `NonVacuity5:483,:740`. |
| `NestedPoolGate` (inside `RootClassDS4.nonPoolRoot`) | Uses 0-arg `processor.runtime_stack_height_v1 = .ok height ∧ height ≠ top` | **Consistent with `PoolRootSource4`** (which bypasses `process_instruction`), **CAVEAT**: because `runtime_stack_height_v1` is a 0-arg Aeneas constant, it cannot simultaneously equal `top` and `≠ top` if a future refinement also invokes `process_instruction` at top level. Holds trivially when there are no non-Pool roots (or when non-Pool roots contain no nested Pool CPIs); still carries **UNADOPTED** `RuntimePoolNestedOutcome15`. | Audited in `PoolDoubleSpendSeq4.lean:670-683`. |
| Unadopted proposals remaining (unchanged count: **4**) | `RuntimeFaithful31`, `FaithfulLogs6`, `PoolRootSource4` (generalizing `CheckpointPoolSource58`), `RuntimePoolNestedOutcome15` | **Explicitly flagged UNADOPTED** (never called adopted); zero new runtime rows added. | Same 4 proposals as Pass 4 (`hRootBorrow` removed). |

### Exact `#print axioms` Results (Zero `sorryAx`, Zero `native_decide`, Zero New Axioms)
- `DoubleSpendInductionMulti` (`roots_occupied_and_nodup`, `sequence_multi_occupied_and_nodup`, `no_double_spend_multi`, `same_tx_duplicate_nullifier_not_committed`): `[propext, Quot.sound]`, 0 opaques.
- `PoolCarriedBorrow`: `account_data_length_carried` (std 3 + 6 existing `AspisX2` opaques), `populated_account_carried` (10), `classifier_excludes_occupied_carried` (10), `fresh_plan_excludes_occupied_carried` (9), `TerminalCreationCopyVisible.of_copyOneState` (52), `seed_log_copy_at` (14), `created_marker_log_fields_carried` (29), `marker_log_fields_carried` (29), `full_fold_marker_carried` (60), `root_marker_size_carried` (60).
- `PoolDoubleSpendSeq58V2`: `pool_sequence_no_double_spend_fee58_v2` (std 3 + 76 existing `AspisX2` opaques; helpers 1–67).
- `PoolDoubleSpendPreserve58`: `subgoal_i_marker_sized_writes` (std 3 + 65), `subgoal_ii_no_marker_lamport_debit` (`[propext]` + 3), `subgoal_iii_no_marker_owner_change_atom` (std 3 + 1), `subgoal_iii_no_marker_owner_change_log` (`[propext]` + 3), `fold_preserves_occupied_marker` (std 3 + 3), `hPoolPreserve_discharged` (std 3 + 75), `pool_sequence_no_double_spend_fee58_v3` (std 3 + 76).
- `PoolDoubleSpendSeq58V3`: `pool_sequence_no_double_spend_fee58_v3` (std 3 + 77 existing `AspisX2`/`AspisX1` opaques).
- `PoolDoubleSpendSeq4`: `pool_sequence_no_double_spend` (std 3 + 77 existing `AspisX2`/`AspisX1` opaques), `same_tx_double_spend_aborts` (std 3 + 76), `terminal_root_s1_facts` (60), `checkpoint_rootNullifier_none` (41), `deposit_rootNullifier_none` (48), `nested_pool_call_aborts` (76), `nonPool_root_preserves_occupiedMarker` (76).
- `PoolDoubleSpendNonVacuity5`: `concreteWritePost_writeBoundary` (std 3 + 4), `concreteWritePost_writeFrame` (std 3 + 3), `concrete_verifierBoundary` (std 3 + 4), `carried_borrow_changing_state_consistent` (std 3 + 6), `pool_sequence_no_double_spend_nonvacuous` (std 3 + 77), `pool_sequence_no_double_spend_nonvacuous_any` (std 3 + 77), `same_tx_double_spend_aborts_nonvacuous` (std 3 + 76), `pool_sequence_no_double_spend_instantiated` (std 3 + 77), `same_tx_double_spend_aborts_instantiated` (std 3 + 76).

### Compile Receipts (`BUILD_USER@BUILD_HOST`, `OFFLOADS/codex-ds-inv5-20261209`, `format=pin3`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `objects/` sealed `a-w`, Lean revision `e8c4a258c7c`)
| Module | Exit | Wall | Peak RSS | Swap | Source SHA-256 (prefix) | Revision |
|---|---:|---:|---:|---:|---|---|
| `PoolCarriedBorrow` | 0 | 7.64s | 4,624,408 KiB (4.41 GiB) | 0 | `be227ac6ed14` | `e8c4a258c7c` |
| `PoolDoubleSpendSeq58V2` | 0 | 5.99s | 4,913,156 KiB (4.69 GiB) | 0 | `52536d4e11a2` | `e8c4a258c7c` |
| `PoolDoubleSpendPreserve58` | 0 | 41.45s | 5,451,368 KiB (5.20 GiB) | 0 | `bfe37d7b3e93` | `e8c4a258c7c` |
| `PoolDoubleSpendSeq58V3` | 0 | 4.60s | 4,884,148 KiB (4.66 GiB) | 0 | `300e3650a024` | `e8c4a258c7c` |
| `DoubleSpendInductionMulti` | 0 | 0.36s | 485,104 KiB (0.46 GiB) | 0 | `cec4b9fb1a0a` | `e8c4a258c7c` |
| `PoolDoubleSpendSeq4` | 0 | 5.65s | 4,898,792 KiB (4.67 GiB) | 0 | `6713b3163359` | `e8c4a258c7c` |
| `PoolDoubleSpendNonVacuity5` | 0 | 5.16s | 4,902,108 KiB (4.68 GiB) | 0 | `4cde50ea8015` | `e8c4a258c7c` |

---

## Fourth pass (gm-dsinv4)
- **VERDICT**: **PROVED** ONE headline `pool_sequence_no_double_spend` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:956`) + `same_tx_double_spend_aborts` (`:1153`), closing F1–F6 with zero counterexamples found in `programs/aspis-pool`. (a) `txNullifiers` (`:98`) / `committedNullifiers` (`:103`) count EVERY root Pool call in `t.1.instructions` (any position, any count) whose `load_terminal_inputs_v1` yields a nullifier (PrivateTransfer & Withdrawal, with/without fee); `deposit_rootNullifier_none` (`:141`), `checkpoint_rootNullifier_none` (`:462`, via `accounts[1]` length 768 vs 192), `nonPool_rootNullifier_none` (`:132`). (b) `preparation_marker_key_eq_min` (`:505`), `terminal_root_s1_facts` (`:551`), and `terminal_spl_root_preserves_occupied_marker` prove marker-key (no injectivity), S1-pre, S1-post, and S2 for ALL 4 terminal paths (transfers included). (c) `hCheckpointNoNullifier` DROPPED. (F4) `roots_occupied_and_nodup` (`DoubleSpendInductionMulti.lean:58`) threads `OccupiedMarker` root-by-root across `Thread21`; `same_tx_double_spend_aborts` proves two spends of the same nullifier in one tx force `committed = false` and rollback. (F5, option (i)) `nested_pool_call_aborts` (`:685`) proves CPI-invoked Pool calls below any non-Pool root abort (`processor.rs:1264`, `nested_outcome_violator15`), deriving `NoPool44` without assuming `ForeignOnly43`/`NoPool44`.
- **Transaction shapes covered by `hClasses` (`TxClassDS4`, F6)**: `hClasses` is satisfied by every failed transaction obeying `FailedTransactionRow43` and every committed SPL-pool transaction with any number of top-level roots in any order whose Pool roots are `checkpoint`, `deposit`, or `terminal` (PrivateTransfer or Withdrawal, with or without fee, bound to `master`) and whose non-Pool roots obey `CandidateRuntimePoolOwnerWrite` and `NestedPoolGate` — and is silent on Pool `initialize` (`AS8I`) roots, native-SOL direct lamport transfers (`is_native = true`), and transactions violating `AllCallsSucceeded`.
- **Headline verbatim** (`AspisSequenceInvariants.PoolSeq4.pool_sequence_no_double_spend`, `proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:956`):
  ```lean
  theorem pool_sequence_no_double_spend
      (pool master token system : solana_pubkey.Pubkey) (ts : List ObservedTransaction13)
      (before after : PhysicalAccountState) (hThread : Transactions13 ts before after)
      (systemId : solana_sdk_ids.system_program.id = .ok system)
      (tokenId : vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token)
      (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
      (hPoolNeTok : pool ≠ token) (hCodecBridge : PoolVerifierCodecBridge)
      (eqRow bytesRow clone metas builders createExecute createBoundary unsigned signed createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary writeFrame ownerRow hRootBorrow)
      (hClasses : ∀ t ∈ ts, TxClassDS4 pool master unsigned signed verifier writePost t) :
      (committedNullifiers pool ts).Nodup ∧
      AspisSequenceInvariants.Multi.SpentOccupied (Occupied pool) (markerKey pool master) (committedNullifiers pool ts) after ∧
      (∀ n ∈ committedNullifiers pool ts,
        ∃ t ∈ ts, t.1.committed = true ∧ ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
          Execution21.call ix infos sg b a s body ∈ t.1.instructions ∧ ix.program_id = pool ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8) (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok reqBytes) →
            sReq.val = reqBytes.val → AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 sReq = .ok (.Ok rv) →
            (match rv.«public» with | .PrivateTransfer p => p.nullifier | .Withdrawal p => p.nullifier) = n)
  ```
- **Axioms**: `DoubleSpendInductionMulti` (`roots_occupied_and_nodup`, `sequence_multi_occupied_and_nodup`, `no_double_spend_multi`, `same_tx_duplicate_nullifier_not_committed`): `[propext, Quot.sound]`. `PoolDoubleSpendSeq4`: `[propext, Classical.choice, Quot.sound]` + 77 existing `AspisX2`/`AspisX1` opaques (`same_tx_double_spend_aborts`: 76; `nested_pool_call_aborts`: 76; `checkpoint_rootNullifier_none`: 41); **0 `sorryAx`, 0 `native_decide`, 0 new axioms**.
- **Premises before (`V3:668`) → after (`Seq4:956`)**:
  - **Proved**: `hCheckpointNoNullifier` (**dropped**, `checkpoint_rootNullifier_none` + `terminal` counted); single-root restriction (**dropped**, `Thread21` multi-root induction); transfer S1/S2 (**proved** uniformly via `terminal_root_s1_facts` + `terminal_spl_root_preserves_occupied_marker`); `NoPool44` on non-Pool roots (**proved** via `nested_pool_call_aborts`).
  - **Adopted row**: `CandidateRuntimePoolOwnerWrite` (`AtomPoolOwnerWrite` + `ownerRow`, adopted 8 Dec 2026: data, owner, lamports).
  - **Inherited adopted rows (24)**: 18 `root_marker_size` SDK/runtime rows, `bytesRow` (`poolPubkeyBytes`), `builders` (`SystemBuilders12`), `writeFrame` (`poolFrame12`), `hRootBorrow`, `FailedTransactionRow43`, `preprocess13`, `RuntimeStackHeight` + `SdkConstant` (inside `NestedPoolGate`).
  - **Open premises (6)**: `systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok` (deployment); single-master `(infos[0]).key = master` (per terminal root); `hCodecBridge` (proved on `archive wip/e2e`, not on `main`).
  - **Unadopted proposals (4, never called adopted)**: `RuntimeFaithful31` (covers ALL 4 terminal paths — transfer path needs NO further faithfulness proposal), `FaithfulLogs6` (`deposit`/`checkpoint`), `PoolRootSource4` (generalizes `CheckpointPoolSource58` to multi-root Pool calls), and `RuntimePoolNestedOutcome15` (`contracts/RuntimePoolNestedOutcome15.lean:24`, NAMED PENDING — needed for F5 nested Pool CPI rejection).
- **Compile receipts** (`OFFLOADS/codex-ds-inv4-20261208`, `format=pin3`, `6G/8G/swap=0/-M7000`, sealed): `DoubleSpendInductionMulti` — exit `0`, wall `0.37s`, peak RSS `484,848 KiB`, swap `0`, rev `549fa4c072e`; `PoolDoubleSpendSeq4` — exit `0`, wall `5.31s`, peak RSS `4,907,824 KiB` (`4.68 GiB`), swap `0`, rev `d2049cee6db`.

---

## Third pass (gm-dsinv3)
- **VERDICT**: **PROVED** `pool_sequence_no_double_spend_fee58_v3` (`proofs/sequence-invariants/PoolDoubleSpendSeq58V3.lean:668`). (a) `deposit49_txPaymentNullifier_none` (`:275`) PROVES `txPaymentNullifier = none` on all 5 `Tx49` deposit constructors (deposit byte 5 is `0#u8`; terminal `transition_kind` rejects `0#u8`); `NonTerminalPoolTx58.checkpoint` CANNOT follow from `TxClass58.checkpoint` because `TxClass58.checkpoint` constrains only `ix.program_id = pool ∧ ForeignOnly43 pool token body` and admits zero-fee private transfers (`txPaymentNullifier = some n`). (b) `markerKey pool master` (`:321`) is DEFINED from `encode_digest_canonical` + `pool_v1_pair_forest_nullifier_marker_address` (`pack_pool_v1_pair_forest_marker_seed_v1` + `Pubkey.create_with_seed`); `withdrawal_marker_key_eq` (`:460`) & `withdrawalFee_marker_key_eq` (`:498`) PROVE `markerKey pool (a 0).key n = (a 4).key` (key equality only; NO injectivity assumed/proved). (c) `committed_nullifier_verifier_link` (`:593`) links every listed nullifier to the verifier's `decoded.nullifier` via `verifier_nullifier_eq_pool_nullifier`. (d) Reuses `PoolDoubleSpendPreserve58.pool_sequence_no_double_spend_fee58_v3` (`hPoolPreserve` DISCHARGED). (e) `hTerminalFaithful` (`RuntimeFaithful31`), `hDepositFaithful`, `hCheckpointSource` remain UNADOPTED open premises; `CandidateRuntimePoolOwnerWrite` IS adopted (data, owner, lamports).
- **Corollary verbatim** (`AspisSequenceInvariants.PoolSeq58V3.pool_sequence_no_double_spend_fee58_v3`, `proofs/sequence-invariants/PoolDoubleSpendSeq58V3.lean:668`):
  ```lean
  theorem pool_sequence_no_double_spend_fee58_v3
      (pool master token key system : solana_pubkey.Pubkey) (initial : account_write.AccountCopyV1)
      (ts : List ObservedTransaction13) (observations : Observations1) (before after : PhysicalAccountState)
      (hThread : Transactions13 ts before after) (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
      (systemId : solana_sdk_ids.system_program.id = .ok system)
      (hPoolNeSys : ∀ sys, solana_sdk_ids.system_program.id = .ok sys → pool ≠ sys)
      (hSingleMaster) (hCheckpointNoNullifier) (hCodecBridge : PoolVerifierCodecBridge) (hForeignPoolFrame)
      (rowE eqRow clone metas builders createExecute createBoundary unsigned signed createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary writeFrame ownerRow hRootBorrow)
      (hTerminalFaithful) (hDepositFaithful) (hCheckpointSource) :
      (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts).Nodup ∧
      SpentOccupied (Occupied pool) (markerKey pool master)
        (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts) after ∧
      (∀ n ∈ committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts,
        ∃ t ∈ ts, t.1.committed = true ∧ ∃ ix infos sg b a s body, ∃ inputs : pair_forest.TerminalInputsV1,
          t.1.instructions = [.call ix infos sg b a s body] ∧ ix.program_id = pool ∧
          pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧
          ∀ (reqBytes : Array U8 388#usize) (sReq : Slice U8) (rv : AspisX1.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalRequestV1),
            AspisX2.aspis_statement.pool_v1.pair_forest_terminal.encode_pool_v1_pair_forest_terminal_request_v1 inputs.request = .ok (.Ok reqBytes) →
            sReq.val = reqBytes.val → AspisX1.aspis_statement.pool_v1.pair_forest_terminal.decode_pool_v1_pair_forest_terminal_request_v1 sReq = .ok (.Ok rv) →
            (match rv.«public» with | .PrivateTransfer p => p.nullifier | .Withdrawal p => p.nullifier) = n)
  ```
- **Axioms**: `[propext, Classical.choice, Quot.sound]` + 77 existing `AspisX2`/`AspisX1` opaques (`deposit49_txPaymentNullifier_none`: 71; `withdrawal_marker_key_eq`/`withdrawalFee_marker_key_eq`: 67; `committed_nullifier_verifier_link`: 15); **0 `sorryAx`, 0 `native_decide`, 0 new axioms**.
- **Hypotheses before (`V2:727`) → after (`V3:668`)**:
  - **Proved / discharged**: `hPoolPreserve` (**proved** via `PoolDoubleSpendPreserve58`); `hNonTerminalPoolNoNullifier` on `deposit49` (**proved**, `:275`); `hWithdrawalMarkerKey` key-derivation equality (**proved**, `:460`/`:498`, `markerKey` concretely defined `:321`).
  - **Adopted row**: `hForeignPoolFrame` + `ownerRow` (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec 2026: data, owner, lamports).
  - **Inherited adopted rows (22)**: `rowE` (`poolThenSomeUsize24`), 18 `root_marker_size` SDK/runtime rows, `builders` (`SystemBuilders12`), `writeFrame` (`poolFrame12`), `hRootBorrow`.
  - **Open premises (8)**: `systemId` & `hPoolNeSys` (deployment); `hSingleMaster` (scoping: `(a 0).key = master`, unpinned by `TxClassFee58`); `hCheckpointNoNullifier` (scoping: `TxClass58.checkpoint` admits zero-fee private transfers); `hCodecBridge` (cross-program codec agreement, proved on `archive wip/e2e`, not on `main`); and 3 UNADOPTED faithfulness proposals: `hTerminalFaithful` (`RuntimeFaithful31`), `hDepositFaithful` (`FaithfulLogs6`), `hCheckpointSource` (`CheckpointPoolSource58`).
- **Compile receipt** (`OFFLOADS/codex-ds-inv3-20261208`, `format=pin3`, `6G/8G/swap=0/-M7000`, sealed): `PoolDoubleSpendSeq58V3` — exit `0`, wall `4.29s`, peak RSS `4,890,612 KiB` (`4.66 GiB`), swap `0`, revision `e7366d9df88`.

---

## S2 (gm-dspreserve)
- **VERDICT**: **PROVED** — `hPoolPreserve` **DISCHARGED** for `CommittedPoolTx58` (`deposit49`, `withdrawal`, `withdrawalFee`, `checkpoint`) in new module `proofs/sequence-invariants/PoolDoubleSpendPreserve58.lean`; NO new runtime row added beyond adopted `CandidateRuntimePoolOwnerWrite` (projected to Pool CPIs as `PoolCpiOwnerWriteRow`, `:106`). Inductive invariant refined to `OccupiedMarker pool state k` (`Occupied pool state k ∧ (state k).copied_data.deref.val.length = 208`, `:91`), which implies `Occupied pool` in the conclusion. Rust audit (`programs/aspis-pool/src/{processor.rs,account_write.rs,pair_forest.rs}`) found zero counterexamples: no account close, no `realloc`, no `AccountInfo::assign`, and `transfer_lamports_v1` is unreachable in SPL `TxClassFee58` (`is_native = false`; native-only at `pair_forest.rs:3169,3279`).
- **Adopted runtime row (`CandidateRuntimePoolOwnerWrite`, owner 8 Dec ~21:04 UTC / soundness lead 21:10 UTC)**: *"for any execution atom of a program `cur != pool` and any key `k` with `(b k).copied_owner = pool`: the data is unchanged, the owner is unchanged, AND the lamports do not decrease (a non-owner may only credit)."*
- **Subgoal (i) — MARKER-SIZED WRITES (`subgoal_i_marker_sized_writes`, `PoolDoubleSpendPreserve58.lean:532`)**: **PROVED** (all 4 Pool handlers in `SourceLog`: `initialize`, `checkpoint`, `deposit`, `terminal`). Every `Entry.WRITE` targets `a.key ≠ k` for any `OccupiedMarker pool before k`, and any 208-byte Pool-owned write target satisfies `¬ Occupied pool before a.key` (in `terminal`, from `prepare_has_classifier` + `classifier_excludes_occupied`; all other writes target master `≥384 B`, lane `≥768 B`, root-history page `8256 B`/fresh, or fresh initialize/checkpoint PDAs). Axioms: std 3 + 64 existing `AspisX2` opaques; 0 `sorryAx`.
- **Subgoal (ii) — LAMPORTS (`subgoal_ii_no_marker_lamport_debit`, `:1257`; `fold_preserves_occupied_marker`, `:1384`; `deposit_cpis_foreign`, `:1130`; `checkpoint_cpis_foreign`, `:1179`; `terminal_spl_root_preserves_occupied_marker`, `:1502`)**: **PROVED** (reduced to adopted `PoolCpiOwnerWriteRow` + `poolFrame12` + `SystemBuilders12` + `verifierFrame`). Using `every_write_source` (`AspisVaultEveryWrite6`), every direct `WRITE` frames `k` (`poolFrame12`, lamports unchanged), `transfer_lamports_v1` is never called in SPL `TxClassFee58`, and every CPI targets `system` (`SystemBuilt`), `token` (`checked_instruction8`), or the read-only verifier (`verifier_fold`), so `(post k).copied_lamports ≥ (pre k).copied_lamports`. Axioms: `subgoal_ii_no_marker_lamport_debit` = `[propext, solana_pubkey.Pubkey, alloc.rc.Rc, core.cell.RefCell]`; 0 `sorryAx`.
- **Subgoal (iii) — OWNER CHANGES (`subgoal_iii_no_marker_owner_change_atom`, `:1353`; `subgoal_iii_no_marker_owner_change_log`, `:1363`)**: **PROVED** (reduced to adopted `OwnerRow44` + `PoolCpiOwnerWriteRow` + `poolFrame12`). Runtime atoms with nonzero data preserve owner (`owner_kept_nonzero44`, `:1353`), and Pool CPI/WRITE logs preserve `(· k).copied_owner = pool` (`:1363`; all `assign`/`assign_with_seed` calls are System CPIs `system ≠ pool`). Axioms: atom = `[propext, Classical.choice, Quot.sound, solana_pubkey.Pubkey]`; log = `[propext, solana_pubkey.Pubkey, alloc.rc.Rc, core.cell.RefCell]`; 0 `sorryAx`.
- **Assembly (`hPoolPreserve_discharged`, `:1923`) & Theorem restated (`pool_sequence_no_double_spend_fee58_v3`, `:2058`)**:
  ```lean
  theorem pool_sequence_no_double_spend_fee58_v3 (pool token key system : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (markerKey : Array U32 8#usize → solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (observations : Observations1) (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after) (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    (systemId) (hPoolNeSys) (hWithdrawalMarkerKey) (hNonTerminalPoolNoNullifier) (hForeignPoolFrame)
    (eqRow clone metas builders createExecute createBoundary unsigned signed createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary writeFrame ownerRow hRootBorrow)
    (hTerminalFaithful) (hDepositFaithful) (hCheckpointSource) :
    (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts).Nodup ∧
    SpentOccupied (Occupied pool) markerKey (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts) after
  ```
- **Remaining hypotheses (`pool_sequence_no_double_spend_fee58_v3`, `:2058`)**: `hPoolPreserve` **DISCHARGED**. Remaining: **4 non-inherited** (`systemId`/`hPoolNeSys` deployment, `hWithdrawalMarkerKey` single-master binding, `hNonTerminalPoolNoNullifier` `deposit49`/`checkpoint` scoping, `hForeignPoolFrame` **ADOPTED** `CandidateRuntimePoolOwnerWrite`), **21 inherited adopted** SDK/runtime rows (18 from `gm-dsinv2` + `builders : SystemBuilders12`, `writeFrame : poolFrame12`, `ownerRow : PoolCpiOwnerWriteRow`), and **3 unadopted faithfulness rows** (`hTerminalFaithful : RuntimeFaithful31`, `hDepositFaithful : FaithfulLogs6` for `depositTrace`, `hCheckpointSource : CheckpointPoolSource58` `:1874` because `TxClass58.checkpoint` does not record which Pool handler ran).
- **Axioms**: `hPoolPreserve_discharged` and `pool_sequence_no_double_spend_fee58_v3` depend ONLY on `[propext, Classical.choice, Quot.sound]` + existing `AspisX2` opaques; **0 `sorryAx`, 0 `native_decide`, 0 new axioms**.
- **Compile receipt** (`OFFLOADS/codex-ds-preserve-20261208`, `format=pin3`, `6G/8G/swap=0/-M7000`): `PoolDoubleSpendPreserve58` — exit `0`, wall `45.01s`, peak RSS `5,463,016 KiB` (`5.21 GiB`), swap `0`, revision `d78e6be470a`.

---

## Second pass (gm-dsinv2)
- **VERDICT & SCOPE**: PROVED non-vacuous `Nodup` of committed withdrawal/fee-withdrawal nullifiers over `Transactions13` under `TxClassFee58` with `txPaymentNullifier pool` concretely defined from `load_terminal_inputs_v1` (non-vacuity discharged) and `hWithdrawalMarkerPost` (S1-post) discharged from `AspisMarkerFullFold33.root_marker_size` + `write_terminal_accounts_v1`. **ASSUMED, not proved**: `RuntimeFaithful31` (unadopted owner proposal inherited from `root_marker_size`), `hPoolPreserve` (deferred to separate job), `hNonTerminalPoolNoNullifier` (`deposit49`/`checkpoint`), `hWithdrawalMarkerKey` (single-master binding), `hPoolNeSys`. **Explicit scope**: this proves that accepted NULLIFIERS do not repeat; that one note cannot be spent under two different nullifiers is a separate claim (nullifier determinism per note from soundness, and collision resistance of the owner key and nullifier hash): not proved here.
- **Adopted runtime row (`hForeignPoolFrame` = `CandidateRuntimePoolOwnerWrite`, owner 8 Dec ~21:04 UTC / soundness lead 21:10 UTC)**: *"for any execution atom of a program `cur != pool` and any key `k` with `(b k).copied_owner = pool`: the data is unchanged, the owner is unchanged, AND the lamports do not decrease (a non-owner may only credit)."* (`Occupied` uses owner and data only; lamport clause cited verbatim.)
- **Corollary verbatim** (`AspisSequenceInvariants.PoolSeq58V2.pool_sequence_no_double_spend_fee58_v2`, `proofs/sequence-invariants/PoolDoubleSpendSeq58V2.lean:727`):
  ```lean
  theorem pool_sequence_no_double_spend_fee58_v2 (pool token key : solana_pubkey.Pubkey)
    (initial : account_write.AccountCopyV1) (markerKey : Array U32 8#usize → solana_pubkey.Pubkey)
    (ts : List ObservedTransaction13) (observations : Observations1) (before after : PhysicalAccountState)
    (hThread : Transactions13 ts before after) (hClasses : List.Forall₂ (TxClassFee58 pool token key initial) ts observations)
    (hPoolNeSys) (hWithdrawalMarkerKey) (hNonTerminalPoolNoNullifier) (hPoolPreserve) (hForeignPoolFrame)
    (eqRow clone metas createExecute createBoundary unsigned signed createVisible createMeta allocateMeta assignMeta transferMeta unsignedFrame signedFrame createFrame VerifierAccepts response verifier verifierBoundary verifierFrame execute boundary frame writePost writeBoundary)
    (hRootBorrow) (hTerminalFaithful) :
    (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts).Nodup ∧
    SpentOccupied (Occupied pool) markerKey (committedNullifiers (fun t : ObservedTransaction13 => t.1.committed) (txPaymentNullifier pool) ts) after
  ```
- **Supporting theorems (`PoolDoubleSpendSeq58V2.lean`)**: `txPaymentNullifier` (:70, concrete `load_terminal_inputs_v1` extractor); `withdrawal_txPaymentNullifier_eq` (:146) & `withdrawalFee_txPaymentNullifier_eq` (:194, non-vacuity discharged: `txPaymentNullifier pool t = some payload.nullifier`); `foreign_txPaymentNullifier_none` (:240) & `token_txPaymentNullifier_none` (:265); `verifier_nullifier_eq_pool_nullifier` (:296, links Pool request nullifier to verifier's `decoded.nullifier` via named hypothesis `hPoolEncodeVerifierDecode`, proved on `archive wip/e2e` as `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`, not merged/imported here); `run_marker_write_provenance` (:350), `terminal_root_marker_post` (:417), `withdrawal_marker_post_discharged` (:528), `withdrawalFee_marker_post_discharged` (:614) (S1-post discharged from `root_marker_size` + `write_terminal_accounts_v1` `marker_last_write`, NOT size alone).
- **Axioms**: all theorems carry `[propext, Classical.choice, Quot.sound]` + existing translated-library opaques (`pool_sequence_no_double_spend_fee58_v2`: 76 existing `AspisX2` opaques; `verifier_nullifier_eq_pool_nullifier`: 1 existing `AspisX1` opaque `Slice.Insts.CoreCmpPartialEqArray.ne`); **0 `sorryAx`, 0 `native_decide`, 0 new axioms**.
- **Hypotheses before → after**:
  - **Before** (Pass 1, `PoolDoubleSpendSeq58.lean:329`): vacuous free `paymentNullifier` + **6** hypotheses (`hPoolNeSys`, `hWithdrawalMarkerKey`, `hNonWithdrawalNoNullifier` [5 constructors], `hWithdrawalMarkerPost`, `hPoolPreserve`, `hForeignPoolFrame` [unadopted]).
  - **After** (Pass 2, `:727`): `paymentNullifier` concretely defined (`txPaymentNullifier pool`, non-vacuity discharged); `hWithdrawalMarkerPost` **DISCHARGED**; `hNonWithdrawalNoNullifier` **DISCHARGED** for `failed`/`foreign`/`token`. Remaining: **5 non-inherited** — `hPoolNeSys` (deployment), `hWithdrawalMarkerKey` (single-master binding), `hNonTerminalPoolNoNullifier` (scoping: `deposit49`/`checkpoint` only), `hPoolPreserve` (Pool S2 frame, separate job), `hForeignPoolFrame` (**ADOPTED** runtime row `CandidateRuntimePoolOwnerWrite`) — plus **19 inherited** from `AspisMarkerFullFold33.root_marker_size` (**18 adopted** + **1 UNADOPTED** `RuntimeFaithful31` in `hTerminalFaithful`).
- **Inherited rows from `AspisMarkerFullFold33.root_marker_size` (exact names)**: Adopted (18 + `EntryOwner` inside `WithdrawAntecedent18w`/`FeeAntecedent19w`): `poolPubkeyEq`, `poolAccountInfoClone`, `poolAccountMeta`, `invokeSignedCopyOne`, `copyOneState`, `createWithSeedWritable`, `allocateWithSeedWritable`, `assignWithSeedWritable`, `transferWritable`, `poolInvokeUnsignedFrame`, `poolInvokeSignedFrame`, `copyOneFrame`, `invokeForReturnData`, `poolInvokeFrame`, `invokeSignedCopyTwo`, `poolFrame`, `poolWriteData`, `poolTryBorrowDataBytes` (`hRootBorrow`). Unadopted proposal (1): `AspisContracts.RuntimeFaithful31` (`hTerminalFaithful`).
- **Compile receipt** (`OFFLOADS/codex-ds-inv2-20261208`, `format=pin3`, `6G/8G/swap=0/-M7000`, sealed): `PoolDoubleSpendSeq58V2` — exit `0`, wall `5.37s`, peak RSS `4,915,920 KiB`, swap `0`, revision `377307135e1`.

---

## First pass (gm-dsinv)
VERDICT: PROVED `Nodup` of committed withdrawal/fee-withdrawal nullifiers over `Transactions13` under `TxClassFee58` (and generic sequence induction over arbitrary steps) WITHOUT S4/hash-collision resistance, under 6 explicit remaining hypotheses (1 deployment identity `hPoolNeSys`, 2 class-binding/scoping `hWithdrawalMarkerKey`/`hNonWithdrawalNoNullifier`, 1 Pool S1-post endpoint bridge `hWithdrawalMarkerPost`, 1 Pool S2 whole-root frame `hPoolPreserve`, 1 ASSUMED candidate Solana runtime row `hForeignPoolFrame`); +1 cryptographic hypothesis (`hS4_injective`) only for marker-key `Nodup`. No counterexample/falsification found in `programs/aspis-pool`. `NativeObservedTxClass` not instantiated (its `hAfter` is a lamports-only custody projection incompatible with marker data writes).

## Theorems & Axioms (zero `sorryAx`, zero `native_decide`, zero new axioms)
- `AspisSequenceInvariants.sequence_occupied_and_nodup` (`proofs/sequence-invariants/DoubleSpendInduction.lean:54`), `no_double_spend` (:145), `committed_marker_keys_nodup` (:172): axioms `[propext, Quot.sound]`.
- `AspisSequenceInvariants.PoolSeq58.wire8_nonzero` (`proofs/sequence-invariants/PoolDoubleSpendSeq58.lean:105`), `encoded_marker_nonzero` (:127): axioms `[propext, Classical.choice, Quot.sound]`.
- `occupied_iff_preprocess` (:71), `failed_preserves_occupied` (:86), `zeroed_not_occupied` (:141): std 3 + 1–4 existing `AspisX2` opaque names.
- `txClassFee58_failed_preserves_occupied` (:156), `withdrawal_marker_unoccupied_before` (:214), `withdrawalFee_marker_unoccupied_before` (:240), `pool_sequence_no_double_spend_fee58` (:329), `pool_sequence_marker_keys_nodup_fee58` (:521): std 3 + 67–76 existing `AspisX2` opaque translated-library names (`BoxArray`, `Shared0Slice`, `Slice`, `account_write`, `alloc`, `core`, `processor`, `solana_*`); 0 new axioms.

## Compile Receipts (`OFFLOADS/codex-ds-inv-20261208`, `format=pin3`, `6G/8G/swap=0/-M7000`)
| Module | Exit | Wall | Peak RSS | Swap | Revision |
|---|---:|---:|---:|---:|---|
| `DoubleSpendInduction` | 0 | 0.27s | 479,280 KiB | 0 | `7154ef5e694` |
| `DoubleSpendInduction` (audit) | 0 | 0.14s | 451,932 KiB | 0 | `7154ef5e694` |
| `PoolDoubleSpendSeq58` | 0 | 3.33s | 4,828,848 KiB | 0 | `e7bac7685b6` |

## S1–S4 Status Table
| Step | Status | Evidence / Remaining Gap |
|---|---|---|
| S1-pre | **Discharged** (withdrawal / withdrawalFee) + 2 binding hyps | `withdrawal_marker_unoccupied_before` (:214) & `withdrawalFee_marker_unoccupied_before` (:240) discharge `¬ Occupied pool t.1.before (a 4).key` via `page_zero3 208#usize` + `preprocess13`. Remaining: `hWithdrawalMarkerKey` (`(a 4).key = markerKey n`) and `hNonWithdrawalNoNullifier` (zero-fee private transfers sit in `checkpoint`; fee-bearing private transfers are outside `TxClassFee58`). |
| S1-post | **Partially discharged** (nonzero bytes) + 1 endpoint hyp | `encoded_marker_nonzero` (:127) discharges `page_bytes_are_zero = .ok false` from `encode_validated8` + `encode_wire8` (`"ASNM"` byte `65 ≠ 0`). Remaining: `hWithdrawalMarkerPost` (full-root `RuntimeFaithful31` / `full_fold_marker` owner+bytes linkage to `t.1.after`). |
| S2 | **Preprocess discharged**; 1 Pool hyp + 1 runtime hyp | `occupied_iff_preprocess` (:71) discharges `before → entry` for all committed constructors. Remaining: `hPoolPreserve` (Pool whole-root frame via `every_write_source` + `checked_write_marker_frame8` + `RuntimeFaithfulPool6`) and `hForeignPoolFrame` (candidate runtime row below). |
| S3 | **100% Discharged** | `txClassFee58_failed_preserves_occupied` (:156) from adopted `FailedTransactionRow43` + `hPoolNeSys` (no `RuntimeAtomic6`). |
| S4 | **Not needed for double-spend**; cryptographic only | `pool_sequence_no_double_spend_fee58` needs only determinism of `markerKey`. S4 (`hS4_injective`) is false outright by pigeonhole ($p^8 \approx 2^{248} > 2^{224}$) and holds only up to collision resistance of 224-bit truncated SHA-256 (`pool_v1_pair_forest_marker_seed_v1`) + 256-bit SHA-256 (`Pubkey::create_with_seed`); used only in `pool_sequence_marker_keys_nodup_fee58`. |

## Candidate Runtime Row (NOT ADOPTED — for owner decision)
- **`CandidateRuntimePoolOwnerWrite`** (used as `hForeignPoolFrame`): *"For any execution atom `(b, a)` of a program `cur ≠ pool` and any key `k`, if `(b k).copied_owner = pool` then `(a k).copied_data = (b k).copied_data` and `(a k).copied_owner = pool` (equivalently `rawForeignWrite16 cur pool b a ∧ OwnerRow44 cur b a`)."* Already adopted for `token` (`AspisOwnerDerive44.lean:81`), not yet instantiated for `pool` in `TxClassFee58`.

## Checks Required by Leads
- **Soundness lead**: (1) review `hWithdrawalMarkerPost` & `hPoolPreserve` for discharge via `AspisMarkerFullFold33.root_marker_size`, `AspisVaultEveryWrite6.every_write_source`, `AspisStateWriteExclusion8.checked_write_marker_frame8`, and `RuntimeFaithfulPool6`; (2) confirm whether `TxClassFee58` should be extended with dedicated constructors for zero-fee and fee-bearing private transfers (currently absent or merged into `checkpoint`).
- **Custody lead**: (1) decide whether to add `rawForeignWrite16 cur pool` alongside `rawForeignWrite16 cur token` in `ForeignRules44` / `RawRules16` (candidate row above); (2) note that `NativeObservedTxClass`'s `hAfter` is lamports-only and would need full-state framing to support marker/data invariants.

## Scope of (f): Tree-Root Authenticity (No Proof in This Job)
- Roots live in 8 lanes (`768` B, `tree.root`), append-only root-history pages (`8256` B, 256 roots/page), and immutable retained checkpoints (`192` B, `global_root`). Payments check `checkpoint.master == pool`, `checkpoint.checkpoint_sequence == anchor_sequence`, `checkpoint.global_root == anchor_root` (`pair_forest.rs:2036-2039`). Target invariant: every Pool-owned checkpoint's `global_root` equals the forest hash of 8 lane roots produced solely by Pool `AS8I`/`AS8D`/`ASQ8` appends, and no transaction modifies existing checkpoints. Existing Lean covers only local codec/custody (`AspisCheckpointClass58`, `AspisPoolHashCheckpoint*4`, `AspisVaultWriteCheckpoint6`); no sequence root-authenticity invariant exists yet.
