# Review `gm-rvdsinv4` — Fourth Double-Spend Pass (`codex/ds-inv-20261208` at `042c49510bd`)

- **TARGET LINE**: release on `main 61abe449c8f` (`build/proofs/selection/SELECTION-RELEASE-20261208.tsv`, 9,881 modules, one environment); Pool translation `AspisX2`; custody lane `"fund-v3"`.
- **REVIEWED COMMIT**: `042c49510bd` (`codex/ds-inv-20261208`).
- **REVIEWED FILES**: `proofs/sequence-invariants/DoubleSpendInductionMulti.lean`, `proofs/sequence-invariants/PoolDoubleSpendSeq4.lean`, `proofs/sequence-invariants/PoolDoubleSpendSeq58V3.lean`, `proofs/sequence-invariants/PoolDoubleSpendPreserve58.lean`, `proofs/sequence-invariants/PoolDoubleSpendSeq58V2.lean`, `docs/sequence-invariants/DS-RESULT.md`.
- **VERDICT**: **`BROKEN`**

### Executive Summary

The generic multi-root sequence induction (`DoubleSpendInductionMulti.lean`) and several local single-root lemmas (`deposit_rootNullifier_none`, `preparation_marker_key_eq_min`, `nested_pool_call_aborts`, `nonPool_root_preserves_occupiedMarker`) are genuinely sound. However, **both headline theorems of `PoolDoubleSpendSeq4.lean` are broken by `hRootBorrow`** (`PoolDoubleSpendSeq4.lean:998-1000`, `:1189-1191`):

1. `hRootBorrow : ∀ root : Execution21, AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes (fun key => (root.pre key).copied_data.deref)` quantifies over **every** `Execution21` (and binds every `AccountInfo` by `a.key` to `root.pre a.key`, ignoring `a.data`). Instantiating `hRootBorrow` at two synthetic states of different lengths (e.g., `entry208` and `final209` from `contracts/RuntimeFaithful31.lean:160-165`) proves that `AccountInfo.try_borrow_data` + `Ref::deref` **never succeeds on any `AccountInfo`**.
2. Consequently, from `hRootBorrow` **alone**, `pair_forest.load_terminal_inputs_v1` can never return `.ok (.Ok _)`, so `rootNullifier pool e = none` for every `e`, `txNullifiers pool t = []` for every `t`, and `committedNullifiers pool ts = []` for every `ts`.
3. Therefore:
   - **`pool_sequence_no_double_spend` (`:956`) is vacuous on every sequence containing even one Pool root** (`terminal`, `checkpoint`, or `deposit`): all three conjuncts of its conclusion reduce to `[].Nodup`, `SpentOccupied ... [] after`, and `∀ n ∈ [], ...` directly from `hRootBorrow` alone, without touching `hThread`, `hClasses`, `hCodecBridge`, or any Pool proof.
   - **`same_tx_double_spend_aborts` (`:1153`) has logically inconsistent hypotheses**: `hRootBorrow` entails `txNullifiers pool t = []`, directly contradicting `hDup : ¬ (txNullifiers pool t).Nodup` (`hRootBorrow ∧ hDup ⊢ False`).
4. Even narrowing `∀ root : Execution21` to `∀ t ∈ ts, ∀ root ∈ t.1.instructions` does **not** repair the theorem: `poolTryBorrowDataBytes` is a single-snapshot contract that ignores `a.data`, so it still contradicts any two-root sequence in which any borrowed account's data changes (master, lane, or the nullifier marker itself between root 1 and root 2 in F4). The custody lane already replaced this contract with the adopted pair `PoolBorrowCarried` + `EntryData` (`contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean`, `contracts/EntryData.lean`), which `PoolDoubleSpendSeq4.lean` did not use. (The same defect was inherited from `V2:786`, `Preserve58:1940,2116`, and `V3:730`.)

---

## 1. Fatal Defect: Proof of Vacuity and Inconsistency from `hRootBorrow`

In `PoolDoubleSpendSeq4.lean:998-1000` (`pool_sequence_no_double_spend`) and `:1189-1191` (`same_tx_double_spend_aborts`), `hRootBorrow` has type:
```lean
(hRootBorrow : ∀ root : Execution21,
  AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
    (fun key => (root.pre key).copied_data.deref))
```
Unfolding `AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes` (`proofs/soundness/verifier-and-pool/refine/contracts/S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean:13-18`):
```lean
∀ root : Execution21, ∀ a guard release bytes,
  solana_account_info.AccountInfo.try_borrow_data a = .ok (.Ok guard, release) →
  core.cell.Ref.Insts.CoreOpsDerefDeref.deref guard = .ok bytes →
  bytes = (root.pre a.key).copied_data.deref
```

**Derivation of universal borrow failure and empty nullifiers:**
1. Let `entry208 pool` and `final209 pool` be the two `PhysicalAccountState` values already defined in `proofs/soundness/verifier-and-pool/refine/contracts/RuntimeFaithful31.lean:160-165`, satisfying `(entry208 pool k).copied_data.deref.val.length = 208` and `(final209 pool k).copied_data.deref.val.length = 209` for all `k`.
2. For any `a guard release bytes` with `try_borrow_data a = .ok (.Ok guard, release)` and `deref guard = .ok bytes`:
   - Instantiating `hRootBorrow` at `root := Execution21.atom (entry208 a.key) (entry208 a.key)` gives `bytes.val.length = 208`.
   - Instantiating `hRootBorrow` at `root := Execution21.atom (final209 a.key) (final209 a.key)` gives `bytes.val.length = 209`.
   - Contradiction (`208 = 209`). Hence **no `AccountInfo` can ever successfully borrow and dereference data**.
3. Even more directly, `PoolDoubleSpendSeq4.lean`'s own lemma `load_terminal_account1_len_192` (`:205-293`) instantiated at `before := entry208 pool` and `borrow := hRootBorrow (.atom (entry208 pool) (entry208 pool))` immediately yields:
   - `∀ pool infos data inputs, pair_forest.load_terminal_inputs_v1 pool infos data = .ok (.Ok inputs) → 208 = 192` → `False`.
4. Similarly, `checkpoint_account1_len_768` (`:341-457`) at `entry208 pool` yields `208 = 768` → `False`, so `process_pair_forest_checkpoint_with_runtime_v1` can never succeed under `hRootBorrow`. And `process_pair_forest_deposit_with_runtime_v1` also borrows master/lane data via `try_borrow_data` + `deref`, so it can never succeed under `hRootBorrow` either.
5. By definition of `rootNullifier` (`:84-94`), `txNullifiers` (`:98-100`), and `committedNullifiers` (`:103-106`):
   - `hRootBorrow ⊢ ∀ pool e, rootNullifier pool e = none`
   - `hRootBorrow ⊢ ∀ pool t, txNullifiers pool t = []`
   - `hRootBorrow ⊢ ∀ pool ts, committedNullifiers pool ts = []`
6. **Consequences:**
   - Every conjunct of `pool_sequence_no_double_spend` (`:1004-1022`) follows from `hRootBorrow` alone: `[].Nodup`, `∀ n ∈ [], Occupied pool after (markerKey pool master n)`, and `∀ n ∈ [], ...`. No sequence containing even one `terminal`, `checkpoint`, or `deposit` Pool root can satisfy `hRootBorrow ∧ hClasses`.
   - In `same_tx_double_spend_aborts` (`:1153-1195`), `hDup : ¬ (txNullifiers pool t).Nodup` reduces to `¬ [].Nodup`, which is refutable by `List.nodup_nil`. Hence **`hRootBorrow ∧ hDup ⊢ False`**: its hypotheses are unsatisfiable even synthetically.

**Why restricting `root` to `root ∈ t.1.instructions` is still broken:**
Even if `hRootBorrow` were changed to `∀ t ∈ ts, ∀ r ∈ t.1.instructions, poolTryBorrowDataBytes (fun k => (r.pre k).copied_data.deref)`, `poolTryBorrowDataBytes` ignores the carried `Rc<RefCell<Slice U8>>` handle `a.data` and equates every `a`'s borrowed bytes to `r.pre a.key`. Whenever root `r₁` borrows an account `a` at key `k` (e.g., the lane account or nullifier marker account) and the data at `k` changes before root `r₂`, applying `r₁`'s borrow row and `r₂`'s borrow row to the same `a` forces `(r₁.pre k).copied_data.deref = (r₂.pre k).copied_data.deref`, a contradiction. As `contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:8` explicitly warns: *"A cell interpretation is a snapshot, never an implicit clock."*

---

## 2. Explicit Answers to Questions (1), (2), and (3)

### Question (1): `AllCallsSucceeded`

- **Exact requirement**: Defined in `proofs/soundness/verifier-and-pool/refine/AspisVaultPhysicalCorrected6.lean:13-16`:
  ```lean
  def AllCallsSucceeded : Execution21 → Prop
    | .atom _ _ => True
    | .seq a b => AllCallsSucceeded a ∧ AllCallsSucceeded b
    | .call _ _ _ _ _ success body => success = true ∧ AllCallsSucceeded body
  ```
  It requires that **every** `.call` node anywhere in the `Execution21` tree — the top-level instruction and every nested CPI at every depth — has `success = true`.
- **Where it enters the final theorem**: It enters `pool_sequence_no_double_spend` (`PoolDoubleSpendSeq4.lean:956`) inside `hClasses : ∀ t ∈ ts, TxClassDS4 ... t` (`:1003`), specifically as field `(hAll : ∀ e ∈ t.1.instructions, AllCallsSucceeded e)` of `TxClassDS4.committed` (`:848`). It is **not** required in `TxClassDS4.failed` (`:839-843`). Inside the proof of `pool_sequence_no_double_spend`, `hAll` is used in two places:
  1. **Root-level success**: via `rootSuccess_of_allCalls_call` (`:931-936`), discharging `root.RootSuccess` (`ok = true`) on `checkpoint`, `deposit`, and `terminal` Pool roots so `FaithfulLogs6` and `RuntimeFaithful31` fire (`:1076, :1104, :1123, :1129, :1137`).
  2. **Recursive nested-CPI exclusion**: on every `RootClassDS4.nonPoolRoot`, `hAll` is passed to `nonPool_root_preserves_occupiedMarker` (`:737-750`) → `nested_pool_call_aborts` (`:685-701`) and `tree_preserves_occupiedMarker_of_noPool` (`:705-732`). Every nested `.call` inside `body` is forced to have `success = true`, which contradicts `nested_outcome_violator15` on any nested Pool call and thereby derives `NoPool44 pool body`.
- **Does it exclude any transaction the Solana runtime can COMMIT?**
  **No — it matches Solana's actual commit rule and is NOT narrower.** On the real Solana SVM (Agave `sol_invoke_signed` / `cpi_common`), a caller program **cannot catch or handle a failed CPI**: although the Rust SDK wrappers `invoke` and `invoke_signed` return `ProgramResult`, when any callee returns an error (or panics), the runtime fails the syscall inside the rBPF VM, immediately terminates execution without returning control to the caller, and rolls back the entire transaction atomically. Likewise, any failed top-level instruction aborts and rolls back the entire transaction. Therefore, every transaction that the Solana runtime actually commits has `success = true` on every top-level instruction and every CPI call in its execution tree.
  *(Note: an early docstring in `AspisTransactionRealisation21.lean:43` once wrote "Failed CPIs may be caught", but this was corrected by Owner Item 9 recorded in `AspisVaultPhysicalCorrected6.lean:4`: "Owner item 8 adopts the layered form; item 9 supplies error propagation.")*

---

### Question (2): Coverage of Attacker Shapes F1–F6

Because `hRootBorrow` makes **all** Pool roots unsatisfiable in `pool_sequence_no_double_spend` and makes `same_tx_double_spend_aborts` inconsistent (`False`), we report **both** (A) the status in the **actual final theorem as written** and (B) the status of `TxClassDS4` / the underlying lemmas **if `hRootBorrow` were fixed**.

| Attacker shape | In actual final theorem (with `hRootBorrow`) | In `TxClassDS4` / local lemmas (ignoring `hRootBorrow`) | Exact mechanism / gap |
|---|---|---|---|
| **F1. Multi-root transactions** (e.g., two Pool spends or spend + arbitrary other roots in any order) | **Excluded by `hRootBorrow`** whenever any root is a Pool root (theorem vacuous, `committedNullifiers = []`) | **Covered** for any number/order of `checkpoint`/`deposit`/`terminal` (single `master`, SPL) + non-Pool roots; **excluded by `hClasses`** if any root is `initialize`, a second master's terminal, or native-SOL withdrawal | `txNullifiers` (`:98`) / `Thread21` (`:847`) / `DoubleSpendInductionMulti` (`:58,:146`) handle arbitrary root lists. |
| **F2. Private transfers** (with and without fee) | **Excluded by `hRootBorrow`** (all terminal roots impossible) | **Covered for SPL** (zero-fee and fee-bearing); **excluded by `RuntimeFaithful31`** for fee-bearing **native-SOL** transfers (`is_native = true`) | `rootNullifier` (`:84`), `preparation_marker_key_eq_min` (`:505`), `terminal_root_s1_facts` (`:551`), `terminal_spl_root_preserves_occupied_marker` (`Preserve58:1502`) all cover both `PrivateTransfer` and `Withdrawal` with/without fee. For native-SOL fee settlement, `transfer_lamports_v1` (`pair_forest.rs:3279`) is unlogged in `run`/`fold`, breaking `RuntimeFaithful31`. |
| **F4. Same nullifier twice inside one transaction** (threaded via `Thread21`) | **Broken (`False`)** in `same_tx_double_spend_aborts` (`:1153`: `hRootBorrow ∧ hDup ⊢ False`); vacuous in `pool_sequence_no_double_spend` | **Covered** (single `master`) by `roots_occupied_and_nodup` (`DoubleSpendInductionMulti.lean:58`) threading `OccupiedMarker` across `Thread21`; **excluded** if the two spends target two different masters `master₁ ≠ master₂` | Generic root-by-root threading via `Thread21` is genuinely proved (not evaluated against entry state). Note that even per-root `poolTryBorrowDataBytes` would still fail on F4 because root 1 mutates the marker/lane before root 2 reads it; requires `PoolBorrowCarried` + `EntryData`. |
| **F5. Pool invoked by CPI below an attacker's root** | **Covered as `failed`** if `t.1.committed = false` (`FailedTransactionRow43`); **excluded from `committed`** by `AllCallsSucceeded` + `NestedPoolGate` (which carries unadopted `RuntimePoolNestedOutcome15`) | Same — `nested_pool_call_aborts` (`:685`) does **not** use `hRootBorrow`; it proves `NoPool44 pool body` from `AllCallsSucceeded` + `NestedPoolGate` (`processor.rs:1264` via `nested_outcome_violator15`) | Uses F5 option (i). Depends on the **unadopted** proposal `RuntimePoolNestedOutcome15` (`contracts/RuntimePoolNestedOutcome15.lean:24`) and the 0-argument `processor.runtime_stack_height_v1` equation inside `NestedPoolGate` (`:674-676`), which avoids clashing with top-level `height = top` only because `PoolRootSource4` bypasses `processor.process_instruction`. |
| **F6. Transactions in no class** (outside `TxClassDS4`) | **Ignored / excluded by `hClasses`** (and `hRootBorrow` additionally excludes all Pool-root transactions) | **Ignored / excluded by `hClasses`** | The theorem is silent on any sequence containing even one transaction outside `TxClassDS4`: (1) Pool `initialize` (`AS8I`) roots; (2) multi-master terminal roots (`(infos[0]).key ≠ master`); (3) native-SOL direct lamport transfers (`is_native = true` withdrawals / fee transfers where `transfer_lamports_v1` runs); (4) any transaction failing `RuntimeFaithful31`, `FaithfulLogs6`, `RuntimePoolNestedOutcome15`, `FailedTransactionRow43`, `preprocess13`, `AllCallsSucceeded`, `EntryOwner8`, `AtomPoolOwnerWrite`, `Thread21`, or `TreeEndpoints`. |
| **Checkpoint class & `hCheckpointNoNullifier`** (F2/F3) | `hCheckpointNoNullifier` is **dropped**; however, `hRootBorrow` excludes **both** `checkpoint` and `terminal` roots | **Covered** (`hCheckpointNoNullifier` dropped): `AS8C` checkpoints take `PoolRootSource4.checkpoint` (`checkpoint_rootNullifier_none` `:462` via `accounts[1]` length `768 ≠ 192`), while zero-fee private transfers take `PoolRootSource4.terminal` and are counted in `txNullifiers` | The false hypothesis `hCheckpointNoNullifier` is genuinely eliminated; `checkpoint_rootNullifier_none` itself still takes single-root `poolTryBorrowDataBytes`, so sequence composition needs `PoolBorrowCarried` + `EntryData`. *(Note on F3: `PoolDoubleSpendSeq4.lean` provides one sequence headline `pool_sequence_no_double_spend` plus F4 corollary `same_tx_double_spend_aborts`; the two earlier v3 headlines remain in older untouched files.)* |

---

### Question (3): Open Premises of `pool_sequence_no_double_spend`

Every open premise of `pool_sequence_no_double_spend` (`PoolDoubleSpendSeq4.lean:956-1003`) — including premises packaged inside `hClasses` (`TxClassDS4` / `RootClassDS4` / `PoolRootSource4` / `NestedPoolGate`) — classified as requested:

| Premise | Location | Category | Status |
|---|---|---|---|
| `RuntimeFaithful31` | Inside `hClasses` → `PoolRootSource4.terminal` (`:799`) | **`RuntimeFaithful31`** | **UNADOPTED** |
| `FaithfulLogs6` (on `checkpointTrace` & `depositTrace`) | Inside `hClasses` → `PoolRootSource4.checkpoint` (`:772`), `.deposit` (`:785`) | **`FaithfulLogs6`** | **UNADOPTED** |
| `PoolRootSource4` (generalizes `CheckpointPoolSource58`) | Inside `hClasses` → `RootClassDS4.poolRoot` (`:758-801`, `:813`) | **`CheckpointPoolSource58` (generalized)** | **UNADOPTED** |
| `RuntimePoolNestedOutcome15` | Inside `hClasses` → `RootClassDS4.nonPoolRoot` → `NestedPoolGate` (`:677`) | **Other (unadopted proposal)** | **UNADOPTED** |
| `hRootBorrow` (`∀ root : Execution21, poolTryBorrowDataBytes ...`) | Top-level binder (`:998-1000`) | **Other (BROKEN encoding)** | **UNADOPTED & BROKEN** (mislabeled adopted in `DS-RESULT.md`) |
| `ownerRow : PoolCpiOwnerWriteRow` + `AtomPoolOwnerWrite` | Top-level binder (`:997`) + `RootClassDS4.nonPoolRoot` (`:821`) | **`CandidateRuntimePoolOwnerWrite`** | **ADOPTED** (8 Dec 2026; note `ownerRow` projects atom-level rule onto whole CPIs `u, s, v`) |
| `hCodecBridge : PoolVerifierCodecBridge` | Top-level binder (`:967`) | **Other (missing proof on `main`)** | **OPEN** (proved on `archive wip/e2e`, not on `main`) |
| `hClasses` scoping (no `AS8I` initialize, no non-`TxClassDS4` txs) | Top-level binder (`:1003`) | **Other (class coverage)** | **OPEN** |
| `hMaster` (`(infos[0]).key = master` per terminal root) | Inside `PoolRootSource4.terminal` (`:796`) | **Other (single-master scoping)** | **OPEN** |
| `systemId`, `tokenId`, `hPoolNeSys`, `hPoolNeTok` | Top-level binders (`:962-965`) | **Other (deployment / SDK constants)** | **OPEN** |
| `eqRow`, `bytesRow`, `clone`, `metas`, `builders` (8 rows), `createBoundary`, `createVisible`, `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta`, `unsignedFrame`, `signedFrame`, `createFrame`, `verifierBoundary`, `verifierFrame`, `boundary`, `frame`, `writeBoundary`, `writeFrame` | Top-level binders (`:969-996`) | **Other (adopted SDK/runtime rows)** | **ADOPTED** (20 top-level binders expanding to 27 atomic rows) |
| `FailedTransactionRow43`, `preprocess13`, `AllCallsSucceeded`, `EntryOwner8`, stack-height equations (`runtime_stack_height_v1 = .ok height`, `TRANSACTION_LEVEL_STACK_HEIGHT = .ok top`, `height ≠ top`) | Inside `TxClassDS4` (`:842, :846, :848, :769, :782, :795, :674-676`) | **Other (adopted runtime rows)** | **ADOPTED** (note 0-arg `runtime_stack_height_v1` caveat) |
| `Thread21`, `TreeEndpoints` | Inside `TxClassDS4.committed` (`:847`) / `RootClassDS4.nonPoolRoot` (`:820`) | **Other (execution-tree well-formedness)** | **STRUCTURAL** |

#### Plain-English Assessment of Each Unadopted / Open Premise

1. **`RuntimeFaithful31` (UNADOPTED)**: For any committed top-level Pool `terminal` instruction (`ASQ8` — covering SPL PrivateTransfer and Withdrawal, with or without fee), this asserts that the physical post-state of *every* Solana account at the end of that instruction equals the exact result of folding the ordered sequence of CPI calls and `write_account_data_v1` writes logged by the translated Rust handler (`Combined30.run`) starting from the instruction's entry state, using the interpretations `(unsigned, signed, verifier, writePost)`. In particular, it claims no unlogged direct mutation (such as a direct lamport transfer or untracked account edit) occurs in the compiled SBF binary on top of the logged operations. **Classification**: a **missing source-refinement proof** linking the translated Rust control flow to the Solana execution model (combined with the Solana runtime fact that SBF execution performs only the program's writes and CPIs). Crucially, it is **false** on native-SOL terminal withdrawals and native-SOL fee transfers (`is_native = true`) because `pair_forest.rs:3169,3279` perform direct `transfer_lamports_v1` mutations that `Combined30.run` does not log.

2. **`FaithfulLogs6` on `checkpointTrace` and `depositTrace` (UNADOPTED)**: For any committed top-level Pool `checkpoint` (`AS8C`) or `deposit` (`AS8D`) instruction, this makes the exact same endpoint assertion as `RuntimeFaithful31`: the physical post-state of every account at instruction exit equals the fold of the logged CPIs and `write_account_data_v1` calls produced by `checkpointTrace` or `depositTrace` from entry state. **Classification**: a **missing source-refinement proof** connecting the translated `checkpoint` and `deposit` handlers to `Execution21` physical endpoints (same nature as `RuntimeFaithful31`, instantiated on the other two logged handlers).

3. **`PoolRootSource4`, generalizing `CheckpointPoolSource58` (UNADOPTED)**: For every top-level instruction in a committed transaction addressed to `pool`, this asserts that the instruction is a `.call` that ran one of exactly three inner Pool handlers — `process_pair_forest_checkpoint_with_runtime_v1`, `process_pair_forest_deposit_with_runtime_v1`, or `process_pair_forest_terminal_v1` (pinned to `master` at `accounts[0]`) — returning `.ok (.Ok (), after)`, with `EntryOwner8` and the corresponding unadopted faithfulness row (`FaithfulLogs6` or `RuntimeFaithful31`). It bypasses the real entrypoint `processor.process_instruction` and `dispatch_pool_instruction_v1`, and omits the fourth compiled Pool handler `process_pair_forest_initialize_with_runtime_v1` (`AS8I`). **Classification**: a **missing source-refinement proof** (connecting top-level `Execution21.call` to the deployed `process_instruction` dispatcher and its four handlers, plus discharging `AS8I` initialize and documenting single-master scoping).

4. **`RuntimePoolNestedOutcome15` (UNADOPTED, `contracts/RuntimePoolNestedOutcome15.lean:24`)**: For any nested CPI call targeting `pool` at stack height `height ≠ top`, this asserts that if the raw Solana execution tree marks that CPI call as succeeded (`success = true`), then the translated Rust entrypoint `processor.process_instruction pool accounts ix.data.slice` must have returned `.ok (.Ok ())`. Because `nested_not_success15` proves `process_instruction` always returns `Err` when `height ≠ top` (`processor.rs:1264`), this forces any nested Pool CPI to have `success = false`. **Classification**: a **fact about Solana + missing source-refinement bridge** — specifically, that the Solana runtime invokes the actual deployed SBF binary of `pool` and only marks a CPI call successful if that binary returns `Ok(())`, refined to the Aeneas translation `AspisX2.processor.process_instruction`.

5. **`hRootBorrow` (`∀ root : Execution21, poolTryBorrowDataBytes ...`) (UNADOPTED & BROKEN)**: Literally asserts that a single fixed `AccountInfo`'s `try_borrow_data` + `Ref::deref` result equals `(root.pre a.key).copied_data.deref` simultaneously for *every* `Execution21` tree `root` in existence. **Classification**: **something else — a broken, unsatisfiable formalization error** (NOT a fact about Solana and NOT an adopted row). On real Solana, `AccountInfo.try_borrow_data` reads the account's current cell at that specific instruction's entry, which varies across roots and transactions; it must be replaced by the adopted `PoolBorrowCarried` + per-root `EntryData` rows.

6. **`hCodecBridge : PoolVerifierCodecBridge` (OPEN on `main`)**: Asserts that encoding any `AspisX2` (Pool) `PoolV1PairForestTerminalRequestV1` to 388 bytes and decoding those exact 388 bytes with `AspisX1` (Verifier) yields the exact same request (modulo the `AspisX1 ↔ AspisX2` type isomorphism `poolPoolV1PairForestTerminalRequestV1`). **Classification**: a **missing cross-program proof on `main`** (already proved on branch `archive wip/e2e` as `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`, not merged into `main 61abe449c8f`; not a Solana fact or cryptographic assumption).

---

## 3. Complete Unfolded Statements of Every Headline Theorem

### Headline 1: `AspisSequenceInvariants.PoolSeq4.pool_sequence_no_double_spend` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:956-1022`)

#### Complete Verbatim Statement (Zero Elisions)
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
    (writeFrame : AspisContracts.AccountWriteBoundary.poolFrame12 writePost)
    (ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier)
    (hRootBorrow : ∀ root : Execution21,
      AspisContracts.S2TrustedSdkBorrow.poolTryBorrowDataBytes
        (fun key => (root.pre key).copied_data.deref))
    (hClasses : ∀ t ∈ ts, TxClassDS4 pool master unsigned signed verifier writePost t) :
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

#### Complete Unfolding of Every Referenced Definition

- **Carrier types**:
  - `PhysicalAccountState := solana_pubkey.Pubkey → AspisX2.account_write.AccountCopyV1` (`AccountWriteBoundary_poolWriteData.lean:400` / `:12`).
  - `Execution21` (`AspisTransactionRealisation21.lean:11-27`): inductive with `.atom b a` (`pre = b`, `post = a`), `.call ix accounts signers b a success body` (`pre = b`, `post = if success then a else b`), `.seq x y` (`pre = x.pre`, `post = y.post`). `RootSuccess (.call _ _ _ _ _ s _) := (s = true)`, else `False`.
  - `Transaction21` (`:56-65`): `{ instructions : List Execution21, before entry tentative rolledBack : PhysicalAccountState, committed : Bool }`, `t.after := if t.committed then t.tentative else t.rolledBack`.
  - `ObservedTransaction13 := Transaction21 × List ObservedRoot13` (`AspisVaultTransactionSequence13.lean:27`).
  - `Transactions13` (`:33-35`): `[] → before = after`; `t :: ts → t.1.before = before ∧ Transactions13 ts t.1.after after`.
  - `Thread21` (`AspisTransactionRealisation21.lean:49-51`): `[] → b = a`; `e :: es → e.pre = b ∧ Thread21 es e.post a`.
- **Conclusion definitions**:
  - `rootNullifier pool` (`PoolDoubleSpendSeq4.lean:84-94`): on `.call ix infos _ _ _ _ _`, if `ix.program_id = pool` and `∃ inputs n, AspisX2.pair_forest.load_terminal_inputs_v1 pool infos ix.data.slice = .ok (.Ok inputs) ∧ AspisX2.aspis_statement.pool_v1.pair_forest_terminal.PoolV1PairForestTerminalPaymentV1.nullifier inputs.request.public = .ok n`, returns `some n` (uniquely chosen); otherwise `none`. On `.atom` / `.seq`, `none`.
  - `txNullifiers pool t := t.1.instructions.filterMap (rootNullifier pool)` (`:98-100`).
  - `committedNullifiers pool ts := ts.flatMap (fun t => if t.1.committed = true then txNullifiers pool t else [])` (`:103-106`, `DoubleSpendInductionMulti.lean:47-52`).
  - `Occupied pool s k := (s k).copied_owner = pool ∧ AspisX2.history.page_bytes_are_zero (s k).copied_data.deref = .ok false` (`AspisStateMarkerAdmission.lean:14-17`).
  - `deriveMarkerAddressResult pool master n := do let enc ← AspisX2.aspis_statement.atomic_statement.encode_digest_canonical n; AspisX2.nullifier.pool_v1_pair_forest_nullifier_marker_address pool master enc` (`PoolDoubleSpendSeq58V3.lean:310-315`).
  - `markerKey pool master n` (`:321-327`): if `∃ addr seed, deriveMarkerAddressResult pool master n = .ok (.Ok (addr, seed))` then `addr` else `pool`.
  - `SpentOccupied (Occupied pool) (markerKey pool master) spent after := ∀ n ∈ spent, Occupied pool after (markerKey pool master n)` (`DoubleSpendInductionMulti.lean:36-39`).
- **Codec bridge**:
  - `PoolVerifierCodecBridge` (`PoolDoubleSpendSeq58V3.lean:569-578`): `∀ r b s rv, AspisX2...encode_pool_v1_pair_forest_terminal_request_v1 r = .ok (.Ok b) → s.val = b.val → AspisX1...decode_pool_v1_pair_forest_terminal_request_v1 s = .ok (.Ok rv) → poolPoolV1PairForestTerminalRequestV1 rv = r`.
- **Top-level SDK & runtime contract binders**:
  - `eqRow` (`SdkTypeModels_poolPubkeyEq.lean:10`): `∀ p q, Pubkey.eq p q = .ok (decide (p = q))`.
  - `bytesRow` (`SdkTypeModels_poolPubkeyBytes.lean:9`): `to_bytes` / `new_from_array` inverse laws.
  - `clone` (`S2TrustedSdkBorrow_poolAccountInfoClone.lean:11`): `AccountInfo.clone a = .ok (b, back) → b = a`.
  - `metas` (`SdkInstructionBuilders_poolAccountMeta.lean:9`): `AccountMeta.new` / `new_readonly` field values.
  - `builders : SystemBuilders12` (`AspisVaultPoolFold12.lean:13`): conjunction of 7 System instruction builder `program_id = system` contracts (`create_account`, `transfer`, `allocate`, `assign`, `create_account_with_seed`, `allocate_with_seed`, `assign_with_seed`) ∧ `poolSystemTokenDistinct` (`system ≠ token`).
  - `createBoundary` / `createVisible` / `createFrame` (`RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15-33`): `account_write.invoke_signed_copy_v1 = createExecute`; on `.ok (.Ok copy)`, `signed ix infos seeds before account.key = copy` and non-writable keys are unchanged.
  - `createMeta` / `allocateMeta` / `assignMeta` / `transferMeta`: writable-key projections for `create_account_with_seed` (`payer ∨ account`), `allocate_with_seed` (`account`), `assign_with_seed` (`account`), `transfer` (`payer ∨ account`).
  - `unsignedFrame` / `signedFrame`: `solana_program.program.invoke[_signed] = .ok (.Ok ())` preserves non-writable keys under `unsigned` / `signed`.
  - `verifierInvocation VerifierAccepts response` (`AspisPoolVerifierPredicate.lean:17`): runs `response` and rejects `.Ok data` unless `VerifierAccepts ix accounts data`. `verifierBoundary`: `account_write.invoke_for_return_data_v1 ix infos = verifierInvocation VerifierAccepts response ix infos none`. `verifierFrame`: on `.ok (.Ok returned)`, `verifier ix infos before` preserves non-writable keys.
  - `boundary` / `frame` (`invokeSignedCopyTwo` / `poolFrame`): `account_write.invoke_signed_copy_two_v1 = execute`; on `.ok (.Ok (v, d))`, `signed` preserves non-writable keys.
  - `writeBoundary` (`AccountWriteBoundary_poolWriteData.lean:16`): on valid bounds and `account_write.write_account_data_v1 account start stop bytes = .ok (.Ok ())`, `writePost` preserves owner and lamports of `account.key`, splices `bytes.val` into `[start, stop)`, and frames all `key ≠ account.key`.
  - `writeFrame` (`AspisVaultPoolEffects12.lean:45`): `∀ a start stop bytes before key, a.key ≠ key → writePost a start stop bytes before key = before key`.
  - `ownerRow : PoolCpiOwnerWriteRow pool unsigned signed verifier` (`PoolDoubleSpendPreserve58.lean:106-121`): `∀ ix before key, (before key).copied_owner = pool → ix.program_id ≠ pool →` each of `unsigned`, `signed`, `verifier` leaves `copied_data` and `copied_owner` unchanged and does not decrease `copied_lamports.val`.
  - **`hRootBorrow`** (`PoolDoubleSpendSeq4.lean:998-1000`, `S2TrustedSdkBorrow_poolTryBorrowDataBytes.lean:13-18`): `∀ root : Execution21, ∀ a guard release bytes, AccountInfo.try_borrow_data a = .ok (.Ok guard, release) → Ref.deref guard = .ok bytes → bytes = (root.pre a.key).copied_data.deref` (**BROKEN — implies `try_borrow_data` + `deref` never succeeds**).
- **`hClasses` (`TxClassDS4`, `PoolDoubleSpendSeq4.lean:834-850`)**: for every `t ∈ ts`, either:
  1. **`TxClassDS4.failed`**: `∃ sys, system_program.id = .ok sys ∧ t.1.committed = false ∧ FailedTransactionRow43 sys t.1`, where `FailedTransactionRow43` (`AspisFailedRow43.lean:28-35`) asserts `∃ fp nonce` (both System-owned in `t.1.before`), every owner unchanged, non-payer lamports unchanged, payer lamports non-increasing, and non-nonce data unchanged between `t.1.before` and `t.1.rolledBack`.
  2. **`TxClassDS4.committed`**: `∃ sys, t.1.committed = true`,
     - `preprocess13 sys t.1` (`AspisVaultTransactionSequence13.lean:16-21`): `system_program.id = .ok sys ∧ ∀ k, owner unchanged ∧ (data unchanged ∨ before-owner = sys)` from `t.1.before` to `t.1.entry`;
     - `Thread21 t.1.instructions t.1.entry t.1.tentative`;
     - `∀ e ∈ t.1.instructions, AllCallsSucceeded e` (recursive `success = true` on every `.call` node);
     - `∀ e ∈ t.1.instructions, RootClassDS4 pool master unsigned signed verifier writePost e`, where each root `e` is `.call ix infos sg b a ok body` satisfying either:
       - **`PoolRootSource4.checkpoint`** (`:763-775`): `ix.program_id = pool`, `EntryOwner8 infos e.pre` (`∀ i acc, infos[i] = .ok acc → acc.owner = (e.pre acc.key).copied_owner`), `pair_forest.process_pair_forest_checkpoint_with_runtime_v1 solana pool infos ix.data.slice rent rt = .ok (.Ok (), after)`, and `FaithfulLogs6` (on `e.RootSuccess`, `e.post = fold unsigned signed verifier writePost e.pre log` for the logged CPI/WRITE list `log` of `checkpointTrace`);
       - **`PoolRootSource4.deposit`** (`:776-788`): same for `pair_forest.process_pair_forest_deposit_with_runtime_v1` and `depositTrace`;
       - **`PoolRootSource4.terminal`** (`:789-801`): `ix.program_id = pool`, `EntryOwner8 infos e.pre`, `∀ mAcc, infos[0] = .ok mAcc → mAcc.key = master`, `pair_forest.process_pair_forest_terminal_v1 solana pool infos ix.data.slice slot rent rt = .ok (.Ok (), after)`, and `RuntimeFaithful31` (on `e.RootSuccess`, `e.post = fold unsigned signed verifier writePost e.pre log` for the logged CPI/WRITE list `log` of `Combined30.run`);
       - **`RootClassDS4.nonPoolRoot`** (`:815-823`): `ix.program_id ≠ pool`, `TreeEndpoints e` (structural `body.pre = b ∧ body.post = a` and `x.post = y.pre`), `AtomPoolOwnerWrite pool ix.program_id body` (at every `.atom b' a'` under enclosing program `cur ≠ pool`, any Pool-owned key preserves `copied_data`, `copied_owner = pool`, and `copied_lamports.val ≤`), and `NestedPoolGate pool body` (at every nested `.call ix' infos' ...` with `ix'.program_id = pool`, `∃ height top, processor.runtime_stack_height_v1 = .ok height ∧ solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok top ∧ height ≠ top ∧ (s = true → processor.process_instruction pool infos' ix'.data.slice = .ok (.Ok ()))`).

### Headline 2: `AspisSequenceInvariants.PoolSeq4.same_tx_double_spend_aborts` (`proofs/sequence-invariants/PoolDoubleSpendSeq4.lean:1153-1195`)

Same binders as `pool_sequence_no_double_spend` except omitting `ts`, `before`, `after`, `hThread`, `hCodecBridge`, and replacing `hClasses` with `(t : ObservedTransaction13)`, `(hClass : TxClassDS4 pool master unsigned signed verifier writePost t)`, and `(hDup : ¬ (txNullifiers pool t).Nodup)`, with conclusion:
```lean
t.1.committed = false ∧
(∀ k, OccupiedMarker pool t.1.before k → OccupiedMarker pool t.1.after k)
```
where `OccupiedMarker pool s k := Occupied pool s k ∧ (s k).copied_data.deref.val.length = 208` (`PoolDoubleSpendPreserve58.lean:91-93`). **Hypotheses are inconsistent (`hRootBorrow ∧ hDup ⊢ False`).**

### Generic Module: `AspisSequenceInvariants.Multi` (`proofs/sequence-invariants/DoubleSpendInductionMulti.lean`)

`roots_occupied_and_nodup` (`:58`), `sequence_multi_occupied_and_nodup` (`:146`), `no_double_spend_multi` (`:240`), and `same_tx_duplicate_nullifier_not_committed` (`:276`) have zero project imports, axioms `[propext, Quot.sound]`, and genuinely prove the abstract two-level (transaction + root) sequence induction and duplicate-nullifier abort corollary.

---

## 4. Hypothesis Disposition (`V3:668` → `Seq4:956`), Joint Satisfiability, and Circularity

### Hypothesis Disposition Table (`PoolDoubleSpendSeq58V3.lean:668` → `PoolDoubleSpendSeq4.lean:956`)

| Hypothesis (V3 or Seq4) | Status | Explanation / Discharging Theorem |
|---|---|---|
| `hCheckpointNoNullifier` (V3:690) | **Discharged (dropped)** | Replaced by `PoolRootSource4`: `AS8C` checkpoints use `checkpoint_rootNullifier_none` (`:462`), while zero-fee private transfers enter `PoolRootSource4.terminal` and are counted. |
| Single-root restriction in `TxClassFee58` / `txPaymentNullifier` (V3) | **Discharged (dropped)** | Replaced by `txNullifiers` (`:98`) + `Thread21` multi-root induction (`DoubleSpendInductionMulti.no_double_spend_multi`). |
| `rowE : poolThenSomeUsize24` (V3:701) | **Discharged (dropped)** | No longer needed once `Tx49`/`WithdrawAntecedent18w` were replaced by `PoolRootSource4.terminal` + `preparation_marker_key_eq_min`. |
| `observations`, `key`, `initial` (custody-lane artifacts, V3:670-675) | **Discharged (dropped)** | Decoupled from `TxClassFee58` vault-custody observations. |
| `hForeignPoolFrame` (V3:697) | **Retained (repackaged)** | Replaced by atom-level `AtomPoolOwnerWrite` inside `RootClassDS4.nonPoolRoot` (`:821`) + `nonPool_root_preserves_occupiedMarker` (`:737`). |
| `NoPool44` / `ForeignOnly43` on non-Pool roots (implicit in V3 `TxClassFee58`) | **Replaced by new premise** | Derived via `nested_pool_call_aborts` (`:685`) from `AllCallsSucceeded` + **new** `NestedPoolGate` (carrying unadopted `RuntimePoolNestedOutcome15`). |
| `hSingleMaster` (V3:680) | **Retained (moved into `hClasses`)** | Now `hMaster` on `PoolRootSource4.terminal` (`:796`): `(infos[0]).key = master`. |
| `hTerminalFaithful` (`RuntimeFaithful31`), `hDepositFaithful` (`FaithfulLogs6`), `hCheckpointSource` (`CheckpointPoolSource58`) (V3:734-745) | **Retained (moved into `hClasses`)** | Packaged inside `PoolRootSource4` (`:758-801`); still unadopted. |
| `systemId`, `hPoolNeSys`, `hCodecBridge`, `ownerRow`, 17 `root_marker_size` rows, `builders`, `writeFrame` (V3) | **Retained** | Required for S1-post, S2 preservation, rollback, and verifier codec link. |
| `hRootBorrow` (V3:730) | **Retained (BROKEN)** | Still `∀ root : Execution21, poolTryBorrowDataBytes ...` (`:998-1000`); renders both headlines vacuous/inconsistent. |
| `tokenId`, `hPoolNeTok`, `bytesRow` | **New (top-level)** | Promoted out of `Tx49` / `Fixed10` bundles (`:963, :965, :970`). |
| `TxClassDS4` (`FailedTransactionRow43`, `preprocess13`, `Thread21`, `AllCallsSucceeded`, `TreeEndpoints`, `EntryOwner8`, `AtomPoolOwnerWrite`, `NestedPoolGate`, `PoolRootSource4`) | **New (unified class)** | Replaces `List.Forall₂ (TxClassFee58 ...)` (`:834-850`). |

### Joint Satisfiability for Real Executions

- **Concrete satisfier in the tree**: **None exists** for `pool_sequence_no_double_spend`, `same_tx_double_spend_aborts`, or `TxClassDS4`.
- **Can the remaining hypotheses hold together for real executions?** **NO.**
  - For **`pool_sequence_no_double_spend`**: `hRootBorrow` is **false** for every real Solana execution (where `try_borrow_data` + `deref` succeeds) and is **jointly unsatisfiable** with `hClasses` for every sequence containing even one `terminal`, `checkpoint`, or `deposit` Pool root. Only degenerate models where `try_borrow_data` always fails and `ts` contains zero Pool roots (`committedNullifiers = []`) can satisfy the premises.
  - For **`same_tx_double_spend_aborts`**: **unsatisfiable even in degenerate models** (`hRootBorrow ∧ hDup ⊢ False`).
  - *If `hRootBorrow` were replaced by adopted `PoolBorrowCarried` + per-root `EntryData`*, then real SPL-pool sequences consisting of failed transactions, non-Pool transactions (whose nested Pool CPIs abort), and Pool `checkpoint`/`deposit`/`terminal` (single `master`) transactions could jointly satisfy all hypotheses — still excluding Pool `initialize` (`AS8I`), multi-master terminal spends, and native-SOL withdrawals (`is_native = true`, where `RuntimeFaithful31` fails).

### Does Any Hypothesis Assume the Conclusion or Something Equivalent?

- **`hRootBorrow` is worse than circular**: it does not merely assume `Nodup` — it forces `committedNullifiers pool ts = []`, making all three conclusions of `pool_sequence_no_double_spend` vacuously true and `same_tx_double_spend_aborts` provable from `False`.
- **Other hypotheses**: none directly assumes `Nodup` of nullifiers or `OccupiedMarker` preservation across Pool roots. S1-pre (`classifier_excludes_occupied`), marker-key equality (`preparation_marker_key_eq_min`), S1-post (`terminal_root_marker_post`), S2 Pool write exclusion (`subgoal_i_marker_sized_writes`), and S2 non-Pool preservation (`nonPool_root_preserves_occupiedMarker`) are genuinely derived from the translated Rust functions and runtime/faithfulness rows. *(Minor note: `ownerRow : PoolCpiOwnerWriteRow` states `CandidateRuntimePoolOwnerWrite` for whole CPIs `u, s, v` rather than strictly individual atoms, which implicitly assumes a Pool-called CPI to `system`/`token` does not re-enter `pool` — true on Solana for System and Legacy SPL Token.)*

---

## 5. Sentence-by-Sentence Audit of `docs/sequence-invariants/DS-RESULT.md` ("Fourth pass (gm-dsinv4)")

1. **Line 4 (`VERDICT: PROVED ONE headline pool_sequence_no_double_spend ... + same_tx_double_spend_aborts ..., closing F1–F6`)** — **OVER-CLAIMED / BROKEN**: Both headlines carry the broken `hRootBorrow`, making `pool_sequence_no_double_spend` vacuous on all Pool-root sequences (`committedNullifiers = []`) and `same_tx_double_spend_aborts` inconsistent (`False`). F1, F2, F4 are therefore not closed at the headline level; F5 is reduced to unadopted `RuntimePoolNestedOutcome15`.
2. **Line 4 (`(a) txNullifiers / committedNullifiers ... deposit_rootNullifier_none, checkpoint_rootNullifier_none, nonPool_rootNullifier_none`)** — **Accurate for the definitions and standalone lemmas** (`deposit_rootNullifier_none` and `nonPool_rootNullifier_none` are unconditionally sound; `checkpoint_rootNullifier_none` is sound as a single-snapshot lemma), **broken when composed** into `pool_sequence_no_double_spend` via `hRootBorrow`.
3. **Line 4 (`(b) preparation_marker_key_eq_min, terminal_root_s1_facts, and terminal_spl_root_preserves_occupied_marker prove ... ALL 4 terminal paths`)** — **Accurate locally for SPL** (`preparation_marker_key_eq_min` is unconditional; `terminal_root_s1_facts` and `terminal_spl_root_preserves_occupied_marker` are sound single-snapshot lemmas under `RuntimeFaithful31`), **broken at sequence level** via `hRootBorrow`, and `RuntimeFaithful31` fails on native-SOL withdrawals/fee transfers.
4. **Line 4 (`(c) hCheckpointNoNullifier DROPPED`)** — **Accurate** (removed from `TxClassDS4` and `pool_sequence_no_double_spend`).
5. **Line 4 (`(F4) roots_occupied_and_nodup ... threads OccupiedMarker root-by-root across Thread21; same_tx_double_spend_aborts proves two spends of the same nullifier in one tx force committed = false and rollback`)** — **First half accurate** (`DoubleSpendInductionMulti.roots_occupied_and_nodup` is sound); **second half BROKEN** (`same_tx_double_spend_aborts` has contradictory premises `hRootBorrow ∧ hDup ⊢ False`, and proves `OccupiedMarker`-preserving `FailedTransactionRow43`, not full-state equality).
6. **Line 4 (`(F5, option (i)) nested_pool_call_aborts proves CPI-invoked Pool calls below any non-Pool root abort ..., deriving NoPool44 without assuming ForeignOnly43/NoPool44`)** — **OVER-CLAIMED if read unconditionally**: `nested_pool_call_aborts` is a sound standalone lemma, but it replaces `NoPool44` with `AllCallsSucceeded` + `NestedPoolGate` (carrying **unadopted** `RuntimePoolNestedOutcome15` and 0-argument `runtime_stack_height_v1 = .ok height`).
7. **Line 5 (`Transaction shapes covered by hClasses (TxClassDS4, F6)`)** — **FALSE / INCOMPLETE**:
   - Jointly with `hRootBorrow`, **zero** committed Pool transactions satisfy the theorem's hypotheses.
   - Even ignoring `hRootBorrow`, the exclusion list omits **multi-master terminal transactions** (`(infos[0]).key ≠ master`), omits that `PoolRootSource4` requires unadopted `RuntimeFaithful31`/`FaithfulLogs6` and `nonPoolRoot` requires unadopted `RuntimePoolNestedOutcome15` + `TreeEndpoints`, and imprecisely states `is_native = true` is excluded by `TxClassDS4` (syntactically it is not; it fails `RuntimeFaithful31` only when `transfer_lamports_v1` runs).
8. **Lines 6–27 (`Headline verbatim`)** — **NOT VERBATIM**: Line 15 omits the types of 29 binders `(eqRow bytesRow ... ownerRow hRootBorrow)`, directly concealing the broken universal quantifier `∀ root : Execution21` on `hRootBorrow`.
9. **Line 28 (`Axioms`)** — Source inspection confirms 0 `sorry`, 0 `axiom`, 0 `native_decide` in `DoubleSpendInductionMulti.lean` and `PoolDoubleSpendSeq4.lean` (compile receipts in line 35 come from `OFFLOADS/codex-ds-inv4-20261208` and were not re-run in this read-only review).
10. **Line 30 (`Proved`)** — Same over-claims as line 4 (`NoPool44` is reduced to unadopted `RuntimePoolNestedOutcome15`, not discharged unconditionally; sequence-level claims are vacuous under `hRootBorrow`).
11. **Line 31 (`Adopted row: CandidateRuntimePoolOwnerWrite`)** — Accurate for `AtomPoolOwnerWrite`; slight over-claim for `ownerRow` (`PoolCpiOwnerWriteRow` applies to whole CPIs `u, s, v` rather than strictly individual atoms).
12. **Line 32 (`Inherited adopted rows (24): 18 root_marker_size SDK/runtime rows, bytesRow, builders, writeFrame, hRootBorrow, FailedTransactionRow43, preprocess13, RuntimeStackHeight + SdkConstant`)** — **MULTIPLE ERRORS**:
    - **Mislabeled**: `hRootBorrow` is **NOT** an adopted row (it is a broken universal quantifier over single-snapshot `poolTryBorrowDataBytes`; the adopted read-side row is `PoolBorrowCarried` + `EntryData`).
    - **Double-counted**: `hRootBorrow` was already item 18 of V2's "18 `root_marker_size` rows" (`DS-RESULT.md:118`), and is counted a second time here.
    - **Wrong count / omissions**: The 17 remaining `root_marker_size` binders + `bytesRow` + `builders` (8 rows) + `writeFrame` + `FailedTransactionRow43` + `preprocess13` + 2 stack-height equations do not total 24, and the list **omits** `AllCallsSucceeded` (Owner Item 9), `EntryOwner8` (Owner Item 2), `Thread21`, and `TreeEndpoints`.
13. **Line 33 (`Open premises (6)`)** — **Incomplete**: omits `hClasses` scoping itself (exclusion of `AS8I` initialize, multi-master terminal spends, etc.) and omits `hRootBorrow`.
14. **Line 34 (`Unadopted proposals (4)`)** — Correctly labels `RuntimeFaithful31`, `FaithfulLogs6`, `PoolRootSource4`, and `RuntimePoolNestedOutcome15` as unadopted (and correctly notes SPL transfers need no further faithfulness proposal beyond `RuntimeFaithful31`), but omits `hRootBorrow` (unadopted and broken) and does not note that `PoolRootSource4` bypasses `processor.process_instruction`.

---

## 6. What Is Sound vs. Required Repairs

- **Reusable sound work**: `DoubleSpendInductionMulti.lean` (all 4 theorems), `deposit_rootNullifier_none`, `nonPool_rootNullifier_none`, `preparation_marker_key_eq_min`, `nested_pool_call_aborts`, `nonPool_root_preserves_occupiedMarker`, `committedNullifiers_verifier_link`, and the local single-snapshot proofs `checkpoint_rootNullifier_none`, `terminal_root_s1_facts`, `terminal_spl_root_preserves_occupied_marker` (modulo porting their borrow hypothesis).
- **Mandatory repairs to make the headline non-vacuous and sound**:
  1. **Eliminate `hRootBorrow` / `poolTryBorrowDataBytes`**: Port `AspisMarkerFullFold33.root_marker_size`, `PoolDoubleSpendPreserve58`, and `PoolDoubleSpendSeq4` (`load_terminal_account1_len_192`, `checkpoint_account1_len_768`, `terminal_root_s1_facts`) from single-snapshot `poolTryBorrowDataBytes` to a single global `PoolBorrowCarried cellBytes` paired with per-root `EntryData cellBytes infos e` inside `PoolRootSource4`.
  2. **Prove non-vacuity**: Add a concrete satisfier (at minimum a two-root committed spend witness or a non-vacuity lemma showing `pool_sequence_no_double_spend`'s hypotheses do not entail `committedNullifiers pool ts = []`, and `same_tx_double_spend_aborts`'s hypotheses are consistent with `¬ (txNullifiers pool t).Nodup`).
  3. **Close `AS8I` initialize & document scoping**: Add `initialize` to `PoolRootSource4` (using `subgoal_i_marker_sized_writes`'s existing `.initialize` branch + magic `"AS8I"` disjointness) and list multi-master terminal spends explicitly in F6.
