> **Referee note (lead, 19 Dec):** REFEREE-FUNDS.md is ACCEPT-WITH-SCOPE. `nonvacuity_theoremA5_V2_unconditional` is an empty-history witness with a colliding toy hash and is NOT a non-vacuity result. Conclusion 2 follows from O3 by modus ponens; O5/O6 assume the probability bounds; `t` is unconstrained. The extraction covers rewritten code, not V2-PIN-1. The census finding that V2-PIN-1 has no width-24 initialise/deposit/checkpoint handlers is confirmed.

# Aspis V2 Funds Theorem: Settlement Census, Pool Extraction, and Theorem A5-V2

Target not yet established. The objective for Aspis V2 is more than 128 bits of classical security without grinding within `1,300,000` compute units (CU) for verification and pool settlement in one Solana transaction after proof staging. In this document we audit the difference between V2 settlement at `V2-PIN-1` ([V2-PIN.md](V2-PIN.md)) and V1's audited Pool at `1b85fbcc301` (branch `e2e-sound`, commit `0cc6729ce69`), extract the V2 Pool program with the pinned Charon and Aeneas toolchain, port the reusable building blocks of V1's `theoremA5` into Lean `4.36.0-rc2` under [funds/](funds/), prove `V2.Funds.TheoremA5V2.theoremA5_V2` together with two Lean non-vacuity witnesses on real V2 data, and estimate the remaining work per open obligation.

Six explicit obligations (`O1` through `O6` in [funds/TheoremA5V2.lean](funds/TheoremA5V2.lean)) remain open before the end-to-end V2 funds contract holds for compiled on-chain execution. Those obligations are `ASQ2` nullifier-marker refinement (`O1`), single-master ledger projection alignment (`O2`), `ASQ2` native-SOL vault custody refinement (`O3`), width-24 pool lifecycle implementation (`initialize`, `deposit`, `checkpoint`) together with checkpoint root provenance (`O4`), accepted-run refinement of the rewritten verifier (`AspisV2/Funs.lean`) to the shared-oracle extraction bound (`O5`, tracked separately under `docs/v2-128/refine/`), and the width-24 Poseidon2 collision and node zero-preimage assumptions (`O6`). Throughout this document we label **measured**, **proved**, and **estimated** quantities separately.

---

## 1. Status and Soundness Bounds

In V1 (`proofs/end-to-end/E2ETheoremA5.lean` at `0cc6729ce69`, audited in `docs/end-to-end/AUDIT-FINAL-2.md`), `theoremA5` established nullifier uniqueness, native-SOL vault rent-exempt custody, exact UTXO conservation, and no unearned payout at `104.141939` bits (`exactSoundCost Q k + epsP2Coll Q_P_tot` at `Q = 2^64, k = 2^20`, replacing the earlier `(Q + k) / 2^100` rounding) for the native-SOL F1+F2 scope pinned to `1b85fbcc301`.

For Aspis V2, [PROOF128.md](PROOF128.md) and the compiled Lean `4.36.0-rc2` model in [lean436/](lean436/) replace V1's `2^-100` / `2^-104` STARK terms with the exact-field V2 terms:

- **Proved (model)**: every individual STARK/IOP term in `V2.Sound.cost` lies below `2^-133`, their sum satisfies `V2.Sound.R < V2.Sound.unit133` (`= 2^-133`, `-log2 R = 133.546341` bits without grinding in [PROOF128.md](PROOF128.md)), `readLimit = (659/1000) * 2^-133`, `submitLimit = (7/10) * 2^-133`, and `J 1369 <= (1/10) * 2^-133` ([lean436/Sound/Charges.lean](lean436/Sound/Charges.lean), [lean436/Sound/Campaign.lean](lean436/Sound/Campaign.lean), [lean436/Sound/Record.lean](lean436/Sound/Record.lean)).
- **Proved (funds composition)**: in [funds/TheoremA5V2.lean](funds/TheoremA5V2.lean), we define the combined V2 funds campaign bound
  $$
  \mathrm{v2FundsSoundBound}(Q, A, k, t) = (Q + A)\,\mathrm{readLimit} + k\,\mathrm{submitLimit} + J(Q + A + 1369k) + \mathrm{epsP2Coll24}(t),
  $$
  where $Q$ is the adversary's SHA-256 query count, $A$ bounds additional shared SHA-256 calls outside verifier and adversary, $k$ is the number of verifier submissions (`1,369` SHA-256 calls each), $t$ is the total width-24 Poseidon2 work budget, and $\mathrm{epsP2Coll24}(t) = (9\binom{t}{2} + 7t)\,p^{14}/(p^{24} - t)$ (`0` for $t = 0$, `1` for $t \ge p^{10}$, matching [PROOF128.md](PROOF128.md) §"Combined campaign bound" at $h = 0$). We proved `v2FundsSoundBound_single_lt`, showing that for a single submission ($Q = A = 0, k = 1$), $\mathrm{v2FundsSoundBound}(0, 0, 1, t) < 2^{-133} + \mathrm{epsP2Coll24}(t)$, and strictly below $2^{-133}$ at $t = 0$.
- **Measured (runtime)**: under `V2-PIN-1`, the rewritten verifier ELF `86bd5702...` together with pool ELF `a0f5175f...` executes all eight signed payment classes in one transaction under `1,299,999` CU (peak fixture `1,265,449` CU, worst-case search `1,274,010` CU, analytical ceiling estimated at `1,279,881` CU; [V2-PIN.md](V2-PIN.md) §6).

---

## 2. Settlement Census: V2-PIN-1 vs V1 (`1b85fbcc301`)

We compared the reconstructed `V2-PIN-1` source tree (`de79da20...`, built from base commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc` via Stages 0 through 9 and Stage 11) against the audited V1 release commit `1b85fbcc3012a1ca8d856d671a4f215c82cd5d79`. First, we verified with `git rev-parse` that `1b85fbcc301` and `43efee806653` have byte-identical Git trees for both `programs/` (`8136c798ab390f46b1b000cda0563068e13f3353`) and `crates/aspis-statement/src/pool_v1/` (`32d2bc2b97acd7922d03195d6505195236517cbd`). Every difference in settlement code therefore comes exclusively from the `docs/v2-128/` overlays (`f5w24_pool.py`, `f5h_settlement.py`, and the verifier adapter extraction rewrites in `extract/rewrite.py`).

### 2.1 File-level diff in `programs/aspis-pool/` and `programs/r1-cost-probe/`

All V1 Pool modules outside the four files below (`account_write.rs`, `error.rs`, `history.rs`, `nullifier.rs`, `state.rs`, `vault.rs`, `verifier_registry.rs`) are byte-identical to `1b85fbcc301`.

| File | Change vs `1b85fbcc301` | Overlay source | V1 `theoremA5` lemmas invalidated |
|---|---|---|---|
| `programs/aspis-pool/src/lib.rs` | `+2` lines (`pub mod pair_forest_w24;`, `119` lines total) | `f5w24_pool.py` | None directly (module export only) |
| `programs/aspis-pool/src/pair_forest.rs` | `1`-line visibility change (`pub(crate) fn check_delivery_carrier_bytes_v1`; `11,051` lines total). All V1 `AS8I`/`AS8C`/`AS8D`/`ASQ8` code is untouched. | `f5w24_pool.py` | None on `ASQ8`; V1 `AS8I`/`AS8C`/`AS8D` cannot create width-24 state |
| `programs/aspis-pool/src/processor.rs` | `+15` lines in `dispatch_pool_instruction_v1` (`2,398` lines total): routes `ASQ2` magic (`PAIR_FOREST_TERMINAL_REQUEST_24_MAGIC`) to `pair_forest_w24::process_pair_forest_terminal_w24`. Retains top-level `set_return_data(&[])` and `require_transaction_level_invocation_v1(runtime_stack_height_v1())?`. | `f5w24_pool.py` | V1 top-level dispatch completeness (`AspisRefine.ProcessorDispatch`, `E2EHarvestPoolTrace`) must add the `ASQ2` branch; missing width-24 `AS2I`/`AS2C`/`AS2D` handlers invalidate V1 `SourceStartClean`, `E2ECheckpointRootInvariant`, `E2EPoolLedgerRefinement`, and `E2EAdoptedRows20261219` for V2 |
| `programs/aspis-pool/src/pair_forest_w24.rs` | **New** (`1,145` lines, `18` functions, SHA-256 `bb11049e382e...`): full width-24 `ASQ2` terminal spend handler | `f5w24_pool.py`, hardened by `f5h_settlement.py` | Invalidates V1 `AspisRefine.PairForestTerminal*`, `AspisRefine.NullifierMarker*`, `AspisRefine.NativeSol*`, `E2EHarvestCampaignTrace`, `E2EHarvestRichRecorded`, and `Logged28`/`Combined30`/`Faithful31` trace-log bridges on `ASQ2` |
| `programs/r1-cost-probe/src/lib.rs` and `pool_route.rs` | Admits `ASQ2` alongside `ASQ8` (`304` and `101` lines) and dispatches `ASQ2` to `r1_pool_adapter_w24::process_w24` | `f5w24_pool.py`, `extract/rewrite.py` | Invalidates V1 `AspisX1` verifier dispatch lemmas |
| `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs` | **New** (`644` lines, `17` functions, SHA-256 `bb67958d4d72...` in `V2-PIN-1`): width-24 CPI adapter calling `f5w24_one_tx`, writing `888`-byte `ASR24V01` return data | `f5w24_pool.py`, `f5h_settlement.py`, `extract/rewrite.py` | Invalidates V1 `AspisRefine.R1PoolAdapter`, `E2EHarvestExactSound`, and `E2ETheoremA4` extraction bridge; replaced by `docs/v2-128/refine/*` |
| `crates/aspis-statement/src/pool_v1/` (new `f5w24_*` + `poseidon24.rs`) | Width-24 Poseidon2 (`10`-limb `40`-byte `Digest24`), `PAIR_EMPTY_ROOTS_24[0] = [0; 10]`, `ASQ2` request, `ASR24V01` `888`-byte result, `ASNF24V1` `48`-byte marker | `f5w24_statement.py`, `f5h_settlement.py`, `f5h_security.py` | Invalidates V1 `E2EMerkleForest` and `E2EUtxoConservation` width-16 types and empty-leaf branch (`nodeCompress 0 0` vs V2 `zeroDigest24`); ported and re-proved in `funds/MerkleForest24.lean` and `funds/UtxoConservation24.lean` |

### 2.2 Function-level inventory of `pair_forest_w24.rs` and `r1_pool_adapter_w24.rs`

Every new function in `programs/aspis-pool/src/pair_forest_w24.rs` carries an explicit release-reference citation to the V1 function it ports:

| Function (`pair_forest_w24.rs`) | V1 release reference | Role and A5 lemma impact |
|---|---|---|
| `pool_v1_pair_forest_nullifier_marker_24_address` | `nullifier.rs:25-40` | Derives width-24 marker PDA `[b"aspis-nf24-v1", master, nf[0..32], nf[32..40], bump]`; replaces `create_with_seed` derivation (`O1`) |
| `sol_hash` | Inline helper | Wrapper over `hashv`; causes higher-ranked lifetime failure in Aeneas (specialised to `binding_24` in `pool_rewrite.py`) |
| `require_exact_account_count` | `pair_forest.rs:419-428` | Rejects short (`NotEnoughAccountKeys`) or trailing (`InvalidArgument`) accounts |
| `spend_layout_custody_count_w24` | `pair_forest.rs:1877-1889` | Computes exact custody account count for native SOL (`0`/`2`/`3`) and SPL (`0`/`5`/`7`/`10`) |
| `account_is_zeroed_program_page_24` | `pair_forest.rs:1004-1017` | Checks program ownership, `5,184`-byte size, and all-zero bytes on genesis/rollover page |
| `validate_root_page_24_bytes` | `history.rs:149-219, 279-291` | Checks `RP24` magic, version, capacity, lane key, page number, `filled`, current root retention, and zero unused tail (`O4`) |
| `validate_lane_current_page_24` | `pair_forest.rs:1019-1065` | Validates current root-history page PDA (`Genesis`, `SamePage`, or `Rollover`) (`O4`) |
| `plan_spend_layout_w24` | `pair_forest.rs:1891-2014` | Computes exact indices, checks account count, validates global key uniqueness across all accounts (`O1`, `O3`) |
| `decode_and_validate_inputs_w24` | `pair_forest.rs:514-640, 2016-2077` | Authenticates master PDA, checkpoint PDA, lane PDA, lane mask, anchor sequence, asset ID, deployment domain, and canonical payment fields (`O2`, `O4`) |
| `classify_marker_24` | `nullifier.rs:231-258` | Classifies marker as `PopulateProgramOwnedZeroed`, `CreateOrAllocateSystemOwned`, `NullifierAlreadyConsumed`, or error (`O1`) |
| `prepare_marker_account_24` | `processor.rs:627-657, 1202-1247` | Verifies marker PDA, handles fresh and prefunded system-owned markers, and rechecks program ownership, zeroed image, and rent exemption (`O1`) |
| `fee_account_indices_w24` | `pair_forest.rs:3049-3052` | Selects the five SPL fee-transfer account indices |
| `plan_custody_transfers_w24` | `pair_forest.rs:3055-3176, 3214-3280`, `vault.rs:505-725, 997-1061` | Plans native SOL (`plan_native_withdrawal_transfer_from_identity_v1`, checking rent floor) and SPL transfers before CPI (`O3`) |
| `settle_spl_plan_w24` | `pair_forest.rs:3283-3321`, `vault.rs:751-781` | Executes SPL token CPI and checks exact post-CPI vault/destination deltas (outside native-SOL A5 scope) |
| `settle_custody_w24` | `pair_forest.rs:3283-3345` | Dispatches native `transfer_lamports_v1` and SPL transfers (`O3`) |
| `write_root_page_header_24` | `history.rs:332-409`, `pair_forest.rs:2996-3036` | Writes `64`-byte `RP24` page header (`O4`) |
| `verify_return_and_write_state_w24` | `pair_forest.rs:2258-2300, 2935-3036` | Decodes `888`-byte `ASR24V01`, checks binding hash and `live_seq + 1`, writes lane state, root page, and `ASNF24V1` nullifier marker (`O1`, `O2`, `O4`) |
| `process_pair_forest_terminal_w24` | `pair_forest.rs:2740-3045` | Top-level `ASQ2` handler: Stage 1 inputs, Stage 2 layout/payer/carrier/custody plan/marker prep, Stage 3 registry + verifier CPI, Stage 4 custody settlement, Stage 5 return check + state writes (`O1`–`O4`) |

On the verifier side of the CPI boundary, `programs/r1-cost-probe/src/r1_pool_adapter_w24.rs` (`17` functions: `pool_program_id`, `registry_program_id`, `sol_hash`, `require_readonly_account`, `require_readonly_buffer`, `require_verifier_checkpoint`, `require_distinct_accounts`, `authenticate_registry_w24`, `auth_master_and_registry_w24`, `check_checkpoint_w24`, `decode_lane_boxed_w24`, `decode_afterstate_boxed_w24`, `build_stmt_boxed_w24`, `encode_result_w24`, `process_w24`, `binding_24`, `authenticate_immutable`) mirrors `r1_pool_adapter.rs:170-990` and is already extracted into pinned `AspisV2/Funs.lean` (`d43f8547...`).

### 2.3 Release-check parity audit (13 December rule)

Every release check in V1 `pair_forest.rs`, `nullifier.rs`, `history.rs`, `vault.rs`, `processor.rs`, and `r1_pool_adapter.rs` has a ported counterpart in `pair_forest_w24.rs` and `r1_pool_adapter_w24.rs`, restored by `f5h_settlement.py` (`d7a312b8...`). Under `V2-PIN-1`, the signed LiteSVM negative suite ([v2-pin1-evidence/v2_record_negative_pin1.json](v2-pin1-evidence/v2_record_negative_pin1.json)) executes `61/61` tests under the strict `1,299,999`-CU budget against `86bd5702...` and `a0f5175f...`:

- **Adapter (`36` tests, measured)**: `2` positive controls (`adapter_baseline_v2_ok`, `adapter_v1_flag_clear_valid_ok`) and `34` single-condition rejections with protected account state unchanged (`short_accounts`, `trailing_account`, `duplicate_accounts`, `master_writable`, `vcheck_wrong_len`, `wrong_asset_id`, `wrong_deployment_domain`, registry/checkpoint/lane/immutable-deployment checks).
- **Pool (`25` tests, measured)**: `4` positive controls (`pool_spl_baseline_ok`, `pool_marker_prefunded_succeeds`, `pool_root_page_genesis_ok`, `pool_rollover_boundary_ok`) and `21` single-condition rejections with protected state unchanged (canonical slice mismatch, wrong asset ID, wrong deployment domain, wrong anchor sequence, wrong master identity, uninitialized lane mask, bad system program ID, bad marker owner, malformed program-owned marker, short/trailing/duplicate accounts, native vault below rent, SPL mint wrong owner / uninitialized, SPL post-CPI delta mismatch, root page wrong filled / wrong retained root / nonzero unused tail, rollover missing or nonzero next page).

### 2.4 Four structural findings that drive the V2 funds proof plan

1. **Missing width-24 lifecycle handlers (`O4`)**: `programs/aspis-pool/src/processor.rs` dispatches `ASQ2` for width-24 terminal spends, while `AS8I` (initialize), `AS8C` (checkpoint), and `AS8D` (deposit) remain V1 width-16 (`32`-byte digest) handlers. Current LiteSVM suites pre-seed width-24 `PairForestLaneState24`, `PairForestCheckpoint24`, and `RP24` accounts directly. Consequently, no Pool instruction currently builds an authenticated width-24 Merkle forest from genesis, and V1's `SourceStartClean`, `E2ECheckpointRootInvariant`, and `E2EPoolLedgerRefinement` lemmas cannot be ported until width-24 `initialize`, `deposit`, and `checkpoint` handlers exist, pass signed LiteSVM negative tests, and are extracted.
2. **Opaque write and CPI boundaries in `V2-PIN-1` `pair_forest_w24.rs` (`O1`, `O3`)**: unlike V1 `pair_forest.rs` and `processor.rs`, `V2-PIN-1` `pair_forest_w24.rs` calls raw `try_borrow_mut_data()`, `invoke`, `invoke_signed`, and `get_return_data()` directly rather than `account_write::{write_account_data_v1, invoke_signed_copy_v1, invoke_for_return_data_v1}`. In Aeneas's pure functional model, post-CPI runtime mutations to a newly created marker account are invisible unless returned by value through `AccountCopyV1`. Our extraction rewrite ([funds/pool_rewrite.py](funds/pool_rewrite.py)) aligns `ASQ2`'s writes, marker creation, and verifier CPI with `account_write.rs` (note: SPL `settle_spl_plan_w24` still uses raw `invoke_signed` + `try_borrow_data`, which lies outside the native-SOL A5 scope and should switch to `invoke_signed_copy_two_v1` if SPL refinement is added later).
3. **Stage 4 before Stage 5 ordering (`pair_forest_w24.rs:1122-1132`)**: `V2-PIN-1` calls `settle_custody_w24` (Stage 4) before `verify_return_and_write_state_w24` (Stage 5). Solana transaction atomicity rolls back Stage 4 whenever Stage 5 rejects invalid return data, so no fund loss occurs on-chain, but V1's sequential proof structure authenticates return data before executing custody transfers (`pair_forest.rs:2523-2534`). Either reordering Stage 4/5 in `V2-PIN-2` or adding a rollback-atomicity lemma closes this gap; reordering is cleaner and aligns with V1.
4. **V2 zero empty-leaf convention**: V2 sets `PAIR_EMPTY_ROOTS_24[0] = zeroDigest24` (`[0; 10]`, [PROOF128.md](PROOF128.md) line 219) rather than V1's `nodeCompress zeroDigest zeroDigest`. Spending an unallocated slot therefore yields a node-compression zero-preimage (`nodeCompress first second = zeroDigest24`), which we proved directly in [funds/MerkleForest24.lean](funds/MerkleForest24.lean) and [funds/UtxoConservation24.lean](funds/UtxoConservation24.lean) via `SeqNodeZeroPreimage24`.

---

## 3. V2 Pool Extraction (`AspisV2Pool`) and Proposed `V2-PIN-2` Note

We extracted `programs/aspis-pool` from the exact `V2-PIN-1` source tree (`pool-base/source`) using the pinned Charon (`0.1.315`, `57aa2359...`), `charon-driver` (`6a6552bc...`), Aeneas (`0d21a9ec...`, `230ee9f0...`), `Aeneas.olean` (`1847435c...`), and Lean `4.36.0-rc2` binaries, in the recipe style of [extract/emit_v2.sh](extract/emit_v2.sh) with record-only tool hashes (`ASPIS_TOOL_HASHES=record`). The driver lives at [funds/emit_v2_pool.sh](funds/emit_v2_pool.sh) and the proposed rewrite script at [funds/pool_rewrite.py](funds/pool_rewrite.py).

**Host feature-gate observation**: `crates/aspis-statement/src/pool_v1/mod.rs:445` gates `f5w24_trace` on `#[cfg(not(target_os = "solana"))]` without `feature = "r0"`, whereas `f5w24_trace.rs:489` references `super::f5w24_copy::ACTIVE_ROW_MASKS_24` (gated on `feature = "r0"`). SBF builds omit `f5w24_trace`, while host Charon builds require passing `aspis-statement/r0` and the eight `optimized-terminal` statement audit flags (zero Rust edits needed).

### 3.1 Unmodified `V2-PIN-1` baseline vs strict `AspisV2Pool` extraction (measured)

On unmodified `V2-PIN-1` `programs/aspis-pool`, Charon succeeded (`0` errors, `1,156` function declarations), while diagnostic Aeneas hit `6` unique (`16` total) errors producing `4` `sorry` bodies:
1. `pair_forest_w24.rs:96-98,862`: higher-ranked lifetime passing `sol_hash` to `terminal_result_binding_hash_24` (identical to `r1_pool_adapter_w24.rs:538` in [EXTRACT.md](EXTRACT.md)).
2. `pair_forest.rs:1087`: `append_pair_leaf_from_program_invariant_v1` (compiled only when `v7-pair-forest-one-tx-candidate` enables `pair-forest-deposit-invariant-audit`; absent under V1 `pool.json`'s `r1-split-checkpoint,pair-forest-source-invariant-audit,pair-forest-source-result-invariant-audit` feature set).
3. `pair_forest_w24.rs:982`: `matches!(req.payment, PaymentPublic24::Withdrawal(_))` borrow-context merge on `Box`.
4. `pair_forest_w24.rs:892-954`: raw `try_borrow_mut_data()?` writes in `verify_return_and_write_state_w24`.
5. `pair_forest_w24.rs:132,566,1079`: un-dereferenced `account.owner != program_id`, `marker.key == master_key`, and `vcheck_acct.owner != verifier_acct.key` retaining a temporary `VLoan` on `AccountInfo` across a subsequent call (`InterpProjectors.ml:84`).
6. `pair_forest_w24.rs:546-627`: post-CPI marker recheck calling `classify_marker_24` directly instead of reading `AccountCopyV1` from `invoke_signed_copy_v1`.

Applying [funds/pool_rewrite.py](funds/pool_rewrite.py) resolves all six items without changing on-chain semantics, routes `ASQ2` writes, marker creation, and verifier CPI through `crate::account_write`, and removes `RefMut`, `DerefMut`, `try_borrow_mut_data`, and `get_return_data` from the external boundary inventory. The strict run compiled all `43,882` emitted lines of `AspisV2Pool` (`TypesExternal`, `Types`, `FunsExternal`, and `Funs`) in Lean `4.36.0-rc2` with zero errors, zero `sorry`, and zero swaps. Full receipts and inventories are recorded in [funds/pool-extract-runs.tsv](funds/pool-extract-runs.tsv), [funds/pool-boundaries.txt](funds/pool-boundaries.txt), and [funds/pool-lean.sha256](funds/pool-lean.sha256).

| Run / step (`BUILD_HOST`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Key result / hash |
|---|---:|---:|---:|---:|---|
| Baseline (`V2-PIN-1` unmodified): Charon | `0` | `51.23` | `821,188` | `0` | `1,156` decls, `has_errors = false`, normalised LLBC `3bd67d3c...` |
| Baseline (`V2-PIN-1` unmodified): Aeneas diagnostic | `1` | `169.92` | `3,506,244` | `0` | `16` errors (`6` unique), `4` `sorry` in `Funs.lean`, `40` SDK externals |
| Strict (`pool_rewrite.py`): Charon + inventory | `0` | `3.18` + `1.19` | `514,100` / `725,140` | `0` | `1,209` decls (`has_errors = false`), rewritten `pair_forest_w24.rs` `bafdd5b0...`, normalised LLBC `dcc746e0...` |
| Strict (`pool_rewrite.py`): Aeneas (`-abort-on-error`) | `0` | `215.29` | `5,659,272` | `0` | `0` errors, `0` `sorry`, `43,882` Lean lines; `Types` `6` std / `3` SDK; `Funs` `9` std / `38` SDK / `9` Aspis |
| Strict (`pool_rewrite.py`): Lean `4.36.0-rc2` (`TypesExternal`, `Types`, `FunsExternal`, `Funs`) | `0` | `1.67` / `4.06` / `0.85` / `21.69` | `2,378,376` | `0` | `0` errors, `0` `sorry`; `Funs.lean` `d7b642d2...`, `Types.lean` `57ef3788...`, `FunsExternal` `11971f37...`, `TypesExternal` `35a52c2f...` |

### 3.2 Proposed `V2-PIN-2` note and invalidation assessment (do NOT modify `V2-PIN-1`)

`V2-PIN-1` remains untouched (`pin_check.sh` passes `28/28`). Before beginning Lean pool-refinement proofs (`O1`–`O4`), we recommend promoting a `V2-PIN-2` pin covering (a) the `pool_rewrite.py` boundary alignment in `pair_forest_w24.rs` (plus moving Stage 5 return authentication before Stage 4 custody settlement, and optionally `invoke_signed_copy_two_v1` in `settle_spl_plan_w24`) and (b) the width-24 lifecycle handlers (`AS2I`/`AS2C`/`AS2D`) needed for `O4`. The candidate `AspisV2Pool` extraction artefacts produced from `pool_rewrite.py` on top of `V2-PIN-1` (record-only, not yet promoted) have the following full SHA-256 digests (also recorded in [funds/pool-lean.sha256](funds/pool-lean.sha256)):

| Proposed `V2-PIN-2` candidate artefact (`AspisV2Pool`) | Lines or count | Full SHA-256 |
|---|---:|---|
| Rewritten `programs/aspis-pool/src/pair_forest_w24.rs` | `1,262` lines | `bafdd5b0b00373b3ce884f3e5c5f809aeee5811239087f9f5756de18b8c83824` |
| Normalised LLBC (`out.llbc`) | `1,209` decls (`has_errors = false`) | `dcc746e08f6de5a61a4c39ee09217e494b12a8fddfc59c0d1a9f76a7eac5f8e7` |
| `AspisV2Pool/Funs.lean` | `40,894` lines (`0` errors, `0` `sorry`) | `d7b642d2ebe2acd220301eef8c8fcc03c7f86dd8a2bd8641c92252eab1169fc7` |
| `AspisV2Pool/FunsExternal_Template.lean` | `522` lines (`0` errors) | `11971f3773fc66781c813ecd4320bb17a8dd5977ed5748971aa69265892c2798` |
| `AspisV2Pool/Types.lean` | `2,382` lines (`0` errors, `0` `sorry`) | `57ef3788a6f90a38a63a057350ae501c5c0cd6d61dce9d56a7865b576198da4b` |
| `AspisV2Pool/TypesExternal_Template.lean` | `84` lines (`0` errors) | `35a52c2ffa51af11791d917a487cb85fa2097fc10ac9af09e4a0d7e062b6f6f4` |

Under [V2-PIN.md](V2-PIN.md) §8, the invalidation assessment for a pool-only `V2-PIN-2` is:

1. **Preserved (NOT invalidated)**: base Rust commit `43efee806653`, all verifier overlays, rewritten verifier ELF `86bd5702...`, `AspisV2/*.lean` (`d43f8547...`), `AspisV2Prover/*.lean` (`4dced9af...`), `docs/v2-128/lean436/*`, `docs/v2-128/refine/*` (the separate verifier-refinement track), prover privacy and timing checks, and `v2_record_fixture` / `f5h_diff` / `oct_test`.
2. **Invalidated (must be re-executed on `V2-PIN-2`)**: pool SBF v3 ELF (`aspis_pool.so`, currently `a0f5175f...`), `AspisV2Pool/*.lean` hashes and boundary inventory, the signed eight-payment CU matrix (`f5w24_matrix`), the `61`-test signed negative suite (`v2_record_negative`, expanded with one negative test per new `AS2I`/`AS2C`/`AS2D` check), and `v2_worst_cu` (confirming peak CU stays below `1,299,999`).

---

## 4. Ported A5 Building Blocks, `theoremA5_V2`, and Non-Vacuity

We created six Lean `4.36.0-rc2` modules (`2,808` lines total) in [funds/](funds/), compiled sequentially against the pinned `lean436` and `Aeneas` libraries on `BUILD_HOST` inside capped scopes (`MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `0` swaps, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, standard Lean axioms `[propext, Classical.choice, Quot.sound]` only). Receipts are committed in [funds/runs.tsv](funds/runs.tsv) and [funds/axioms.txt](funds/axioms.txt), reproducible via [funds/check_funds.sh](funds/check_funds.sh).

| Module (`docs/v2-128/`) | Lines | V1 source (`e2e-sound` `0cc6729ce69`) | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (12) | Axioms |
|---|---:|---|---:|---:|---:|---:|---|---|
| [funds/DoubleSpend.lean](funds/DoubleSpend.lean) | `305` | `proofs/end-to-end/DoubleSpendInductionMulti.lean` (verbatim logic, ported to Lean `4.36.0-rc2`) | `0` | `0.36` | `486,924` | `0` | `b35aa8c3ce93` | `propext, Quot.sound` |
| [funds/BoundedCollision.lean](funds/BoundedCollision.lean) | `161` | `proofs/end-to-end/E2EBoundedCollision.lean` + `PROOF128.md` `epsP2Coll24` | `0` | `1.26` | `2,174,772` | `0` | `5665727b8158` | `propext, Classical.choice, Quot.sound` |
| [funds/MerkleForest24.lean](funds/MerkleForest24.lean) | `436` | `proofs/end-to-end/E2EMerkleForest.lean` (24-level forest, `Digest24`, `emptyLeaf = zeroDigest24`) | `0` | `1.96` | `1,553,348` | `0` | `2395169558de` | `propext, Classical.choice, Quot.sound` |
| [funds/UtxoConservation24.lean](funds/UtxoConservation24.lean) | `1,048` | `proofs/end-to-end/E2EUtxoConservation.lean` (`SpendRelation24`, `SeqNodeZeroPreimage24`, exact conservation, no unearned payout) | `0` | `2.96` | `2,207,988` | `0` | `a5d153c86004` | `propext, Classical.choice, Quot.sound` |
| [funds/TheoremA5V2.lean](funds/TheoremA5V2.lean) | `301` | `proofs/end-to-end/E2ETheoremA5.lean` + `lean436/Sound/{Campaign,Charges,Model,Record}.lean` | `0` | `1.34` | `3,225,004` | `0` | `a82fcffe51a7` | `propext, Classical.choice, Quot.sound` |
| [funds/NonVacuityV2.lean](funds/NonVacuityV2.lean) | `557` | `proofs/end-to-end/E2ETheoremA5ConditionalNonVacuity.lean` + `lean436/P6/Parameters.lean` | `0` | `2.09` | `3,251,260` | `0` | `7af232be7e78` | `propext, Classical.choice, Quot.sound` |

### 4.1 What `theoremA5_V2` proves

Under `V2FundsOpenObligations` (`O1`–`O6`), `V2.Funds.TheoremA5V2.theoremA5_V2` proves five conjuncts simultaneously:
1. **Nullifier uniqueness and marker occupancy** (deterministic on every sample $\omega$): committed multi-root transaction nullifiers are duplicate-free (`Nodup`) and every committed nullifier's marker PDA is occupied in `afterState ω`.
2. **Native-SOL vault custody** (deterministic on every sample $\omega$): every tracked native-SOL vault retains Pool ownership and a lamport balance at or above its rent-exempt floor.
3. **Deterministic conservation, no double spend, and no unearned payout**: on every sample $\omega$ where extraction succeeds and no width-24 Poseidon2 break (`SeqPoseidon2Break24`: node compression collision, note commitment collision, owner-key collision, or node-compression zero-preimage) occurs, the spent notes are `Nodup`, $\mathrm{totalDeposited} = \mathrm{totalWithdrawn} + \mathrm{totalFees} + \mathrm{unspentValue}$, and $\mathrm{totalWithdrawn} + \mathrm{totalFees} \le \mathrm{totalDeposited}$.
4. **Probabilistic campaign funds bound**: $\mu(\mathrm{TheoremA5V2Bad}) \le \mathrm{v2FundsSoundBound}(Q, A, k, t)$.
5. **V2 per-submission STARK/IOP bound**: `V2.Sound.R < V2.Sound.unit133` (`< 2^-133` without grinding).

### 4.2 Lean non-vacuity on real V2 data

To confirm that `V2FundsOpenObligations` is simultaneously satisfiable and not vacuously false, [funds/NonVacuityV2.lean](funds/NonVacuityV2.lean) provides two machine-checked instances using real Aspis V2 `SOL-withdrawal-fee37` fixture parameters (deposit `1,000,000` lamports, withdrawal `250,000`, fee `37`, change `749,963`, rent floor `890,880`, vault transition `1,003,890,897 -> 1,003,640,860`):

1. `nonvacuity_theoremA5_V2_realPoseidon24`: instantiates `HashOps24` with the exact V2 Plonky3 `0.6.1` width-24 Poseidon2 permutation (`P6.Parameters.fullConstants`, `partialConstants`, domains `0x41530001..0x41530003`, node tweak `0x41531005`), proves `SpendRelation24` on the 24-level Merkle path and all obligations `O1`–`O5`, and applies `theoremA5_V2` at `Q = 0, A = 0, k = 1, t = 2^38` (taking only the single local non-collision premise `¬ SeqPoseidon2Break24` so the Lean kernel avoids reducing 30-round Poseidon2 permutations).
2. `nonvacuity_theoremA5_V2_unconditional`: zero hypotheses, instantiating `theoremA5_V2` at `Q = 0, A = 0, k = 1, t = 0` with `v2FundsSoundBound 0 0 1 0 < 2^-133` and `V2.Sound.R < 2^-133`.

---

## 5. Plan and Job-Hour Estimates per Remaining Obligation

All time figures below are **estimated** engineering and Lean proof-engineering job-hours based on the measured effort of V1 `e2e-sound` (`AUDIT-FINAL-2.md`) and the smaller diff surface of V2 Pool (`1,145` new lines in `pair_forest_w24.rs`).

| Obligation | Scope and concrete deliverable | Owner / dependency | Estimated job-hours |
|---|---|---|---:|
| **Pin `V2-PIN-2` (Pool)** | Land `pool_rewrite.py` boundary alignment, move Stage 5 return check before Stage 4 custody settlement, implement width-24 `AS2I`/`AS2C`/`AS2D` handlers in `aspis-pool`, add signed LiteSVM negative tests (one per new check), re-run strict `1,299,999`-CU matrix + `v2_worst_cu`, and freeze `AspisV2Pool` | Pool engineer + lead approval for `V2-PIN-2` | `18–26` h |
| **`O1`: Pool `ASQ2` nullifier-marker refinement** | Prove `S1`/`S2`/`S3` occupancy invariants (`classify_marker_24`, `prepare_marker_account_24`, `verify_return_and_write_state_w24`) over `AspisV2Pool/Funs.lean`, reusing V1 `AdoptedTxRows` / `FeeRollback43` runtime rows | Proof engineer (depends on `V2-PIN-2` `AspisV2Pool`) | `20–30` h |
| **`O2`: Ledger projection alignment** | Connect `ASQ2` committed roots and decoded `PublicPayment24` fields to `LedgerEvent24` and prove `o2_ledgerNullifiers_sub` | Proof engineer (parallel with `O1`) | `6–10` h |
| **`O3`: Native-SOL vault custody refinement** | Port V1 `AspisRefine.NativeSol` lemmas to `plan_custody_transfers_w24`, `settle_custody_w24`, and `transfer_lamports_v1` in `AspisV2Pool/Funs.lean` | Proof engineer | `10–16` h |
| **`O4`: Width-24 lifecycle & checkpoint root provenance** | Port V1 `E2ECheckpointRootInvariant`, `E2EPoolLedgerRefinement`, and `SourceStartClean` to `AS2I`/`AS2C`/`AS2D`/`ASQ2` in `AspisV2Pool/Funs.lean` | Proof engineer (depends on `V2-PIN-2` `AS2I`/`AS2C`/`AS2D`) | `28–42` h |
| **`O5`: Verifier accepted-run refinement & shared-oracle campaign** | Connect `AspisV2` (`r1_pool_adapter_w24` + `f5w24_one_tx`) to `V2.Sound.fresh_campaign` and `V2.Sound.RO.Exchange.Strict.Run.Online`, transporting shared SHA-256 logs across Pool + Verifier CPI | Separate verifier-refinement track (`docs/v2-128/refine/*`) + campaign glue | `45–70` h (campaign bridge `16–24` h after `refine/*` completes) |
| **`O6`: Width-24 Poseidon2 cryptographic assumption** | Documented cryptographic assumption (`PROOF128.md` lines 223–255: CR + node zero-preimage for fixed Plonky3 `0.6.1` width-24 Poseidon2); no Lean proof expected, remains explicit named hypothesis | Cryptographic assumption (explicit on headline theorem) | `0` h (keep explicit) |
| **Conditional non-vacuity on real `AspisV2Pool` + independent clean replay** | Upgrade `NonVacuityV2.lean` to execute the real extracted `AspisV2Pool` entrypoint, run clean-object replay + independent audit (matching V1 `AUDIT-FINAL-2.md`) | Proof engineer + independent auditor | `14–22` h |
| **Total estimated remaining** | End-to-end native-SOL V2 funds theorem (`theoremA5_V2` with `O1`–`O5` discharged) | | **`141–216` h** (`96–146` h excluding `refine/*` verifier core) |

---

## Where this comes from

All verification checks, Charon/Aeneas pool extractions, and Lean `4.36.0-rc2` compilations were run on `BUILD_USER@BUILD_HOST` from `V2-PIN-1` (`pin_check.sh` passing `28/28`, base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`) inside `systemd-run --user --scope -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `-j3`, release optimisation, and zero swap. No files outside `docs/v2-128/` were edited, `V2-PIN-1` was not modified, and no network transactions or deployments were performed. Reproduce the Lean funds proofs with `bash docs/v2-128/funds/check_funds.sh <work_dir>` and the V2 pool extraction with `bash docs/v2-128/funds/emit_v2_pool.sh strict <work_dir>`.
