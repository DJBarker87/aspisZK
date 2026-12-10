TARGET: pin of 9 December 2026 = origin main f8885630f3c (Rust 61f7a4126a5); pool translation AspisX2/Funs.lean sha256 b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708, verifier AspisX1/Funs.lean a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a; prover build QUICK only; wasm32 page.

# M-F1-9: Native SOL Pool Dispatch and Transaction Class Exhaustiveness — Statement and Findings

## FINDINGS (Paths / Model Mismatches Found Before Proof Work)

Inspecting the pinned translated pool entrypoint (`proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean`, sha256 `b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708`) against `NativeObservedTxClass` (`proofs/soundness/verifier-and-pool/refine/AspisNativePhysicalSeq.lean:72-239`) and `OracleNativeTxClass` (`proofs/end-to-end/E2ENativeDebitsJoin.lean:437-605`) yields **zero unmapped single-instruction vault-debiting paths in the Pool's Rust/Lean code**, and **three concrete structural findings** where a real committed transaction changing the vault fails to map verbatim to the existing `NativeObservedTxClass` / `OracleNativeTxClass` constructors:

### Finding 1 (CRITICAL — `NativeObservedTxClass.{nativeWithdraw, nativeTransferFee, nativeWithdrawFee}` Have Two Unsatisfiability Bugs on Real Solana Transactions)

- **Where**: `NativeObservedTxClass.{nativeWithdraw, nativeTransferFee, nativeWithdrawFee}` (`AspisNativePhysicalSeq.lean:131-138, 169-176, 207-218`) and mirrored in `OracleNativeTxClass.{nativeWithdraw, nativeTransferFee, nativeWithdrawFee}` (`E2ENativeDebitsJoin.lean:497-504, 535-542, 573-584`).
- **Finding 1a (Whole-State `hAfter` Equality)**:
  - Every successful `ASQ8` terminal instruction (`pair_forest.process_pair_forest_terminal_with_host_v1`, `AspisX2/Funs.lean:29122-29190`) calls `write_terminal_accounts_v1` (`:26636-26695`), writing `lane` (`accounts[2]`), `root_history_page` (`accounts[page_index]`), and `nullifier_marker` (`accounts[layout.marker_index]`) via `account_write.write_account_data_v1`, and may call `create_pair_forest_nullifier_marker_if_needed_v1` (`:26984-27014`) debiting rent from `payer`; Solana transaction preprocessing also debits transaction fees from `payer`.
  - Yet `hAfter` asserts whole-state function equality `t.1.after = post vault_account dest_account wplan.amount t.1.before` (and iterated `post` for `nativeWithdrawFee`) over ALL `Pubkey`s, while `AccountWriteBoundary.transferLamportsPoolFnV2 post` (`NativeSolRuntimeBoundaryV2.lean:101`) asserts `∀ k, k ≠ fromAcc.key → k ≠ toAcc.key → after k = before k`.
  - Any real committed `ASQ8` transaction that mutates `lane`, `root_history_page`, `nullifier_marker`, or `payer` violates `t.1.after = post ... t.1.before` on those keys. Note that `nativeDeposit` (`AspisNativePhysicalSeq.lean:101`) already uses only the vault-key projection `t.1.after vaultKey = vault_after`, and `native_layer2_all_kinds` (`AspisNativePhysicalSeq.lean:279, 294, 310`) only ever evaluates `hAfter` at `vaultKey`.
- **Finding 1b (EMPTY-THEOREM BUG — Unconstrained `∀ layout : PairForestSpendLayoutV1` in `hAfter`)**:
  - Look at `hAfter` in `AspisNativePhysicalSeq.lean:131-138` (and identically at `:169-176` and `:207-218`):
    ```lean
    hAfter : ∀ (vault_account dest_account : AccountInfo)
        (layout : pair_forest.PairForestSpendLayoutV1)
        (wplan : vault.NativeWithdrawalTransferPlanV1),
      Slice.index_usize accounts layout.token_start = .ok vault_account →
      Slice.index_usize accounts (Std.Usize.wrapping_add layout.token_start 1#usize) = .ok dest_account →
      wplan.amount.val = wit * NATIVE_SOL_UNIT →
      vault_account.key = vaultKey ∧
      t.1.after = post vault_account dest_account wplan.amount t.1.before
    ```
  - `layout : PairForestSpendLayoutV1` (`AspisX2/Types.lean:1708-1718`) is a plain record with an unconstrained `token_start : Usize` field — `hAfter` does **NOT** constrain `layout` to be the layout computed by `plan_pair_forest_spend_layout_v1`!
  - Consequently, for **EVERY** `accounts` slice of length `≥ 3` with `accounts[0].key ≠ accounts[1].key` (which holds for every real `ASQ8` call — `load_terminal_inputs_v1` requires `accounts.len > 2`, `accounts[0] = master`, `accounts[1] = checkpoint`, and `plan_pair_forest_spend_layout_v1` enforces distinct account keys!) and `wit * 10^6 < 2^64`, instantiating `hAfter` at `token_start = 0#usize` yields `accounts[0].key = vaultKey`, and instantiating it at `token_start = 1#usize` yields `accounts[1].key = vaultKey`, contradicting `accounts[0].key ≠ accounts[1].key`!
  - Thus `NativeObservedTxClass.{nativeWithdraw, nativeTransferFee, nativeWithdrawFee}` (and `OracleNativeTxClass.{nativeWithdraw, nativeTransferFee, nativeWithdrawFee}`) are **PROVABLY UNSATISFIABLE (EMPTY)** on every real `ASQ8` terminal transaction! We formalize this exact refutation as a machine-checked counterexample theorem `nativeObserved_withdraw_hAfter_unsatisfiable` in `proofs/end-to-end/E2ENativeExhaustedJoin.lean`.
- **Resolution in our proof work (without editing files outside `proofs/end-to-end/`)**: We will NOT assume a false whole-state equality or an unsatisfiable unconstrained `∀ layout`. In `proofs/end-to-end/E2ENativeExhaustedJoin.lean` we define the **repaired** `VaultProjectedNativeTxClass` and `VaultProjectedOracleNativeTxClass` where:
  1. `layout`, `wplan`, and `fplan` are pinned to the **actual forward run's** outputs of `plan_pair_forest_spend_layout_v1`, `plan_terminal_withdrawal_v1`, and `plan_terminal_fee_after_withdrawal_v1` (eliminating Finding 1b), AND
  2. `hAfterVault` asserts ONLY the vault-key projection `t.1.after vaultKey = post ... t.1.before vaultKey` (eliminating Finding 1a),
  and prove deterministic additive sequence solvency (`vault_projected_sequence_solvency_additive`), dispatch & transaction exhaustiveness (`pool_call_exhaustiveness_vault_projected`, `tx_exhaustiveness_vault_projected`), and the repaired `native_debits_backed_unaided_exhausted` corollary directly over the upstream Layer-1 theorems (`native_deposit_entrypoint_layer1`, `native_withdraw_layer1`, `native_transfer_fee_layer1`, `native_withdraw_fee_layer1`) and `AspisX2.processor.process_instruction`.

### Finding 2 (CRITICAL — Multi-Instruction Solana Transactions with ≥ 2 Vault-Touching Instructions Map to NO Single `NativeObservedTxClass` Constructor)

- **Where**: `Transaction21.instructions : List Execution21` (`AspisTransactionRealisation21.lean:56-65`) vs `NativeObservedTxClass` (`AspisNativePhysicalSeq.lean:72-239`).
- **What the code does**: `processor.require_transaction_level_invocation_v1` (`AspisX2/Funs.lean:32505-32519`, called by `processor.process_instruction` at `:32643`) rejects **nested CPI** invocations of `program_id` (`height ≠ TRANSACTION_LEVEL_STACK_HEIGHT`). It does **not** prevent a single committed Solana transaction from containing multiple **top-level** instructions that touch `vaultKey`, such as:
  1. a foreign System `transfer(attacker, vaultKey, δ)` donating SOL to `vaultKey` followed by a Pool `ASQ8` native withdrawal (or `AS8D` deposit) in the same transaction;
  2. two Pool instructions touching `vaultKey` in one transaction (`AS8D` + `ASQ8`, two `AS8D` deposits, or two `ASQ8` withdrawals).
- **Conflict**: No constructor of `NativeObservedTxClass` covers a single transaction whose net vault transition is a composition of ≥ 2 vault-touching top-level instructions (`outsideDonation` requires `txNoCallTo program_id t.1`; `nativeDeposit`/`nativeWithdraw`/`nativeTransferFee`/`nativeWithdrawFee` each describe a single Pool call whose entry state equals `t.1.before` and post state equals `t.1.after`; `nonVaultTx` requires `t.1.after vaultKey = t.1.before vaultKey`; `failedTx` requires `t.1.committed = false`).
- **Scope / resolution**:
  - For any **single-vault-step transaction** (at most one top-level instruction in `t.1.instructions` changes `vaultKey`, including real Aspis settlement transactions `[ComputeBudget..., DeliveryCarrier, Pool ASQ8]` where only the single `ASQ8` instruction touches `vaultKey`), our dispatch exhaustiveness theorem covers every Pool instruction tag exhaustively.
  - For arbitrary **multi-instruction transactions**, exhaustiveness holds at the **per-top-level-instruction** level (`Thread21` over `t.1.instructions` after fee/nonce preprocessing): every committed instruction in `t.1.instructions` is either a non-Pool instruction (covered by the Solana ownership rule `nativeVaultOutsideRuleV2`) or a top-level Pool `process_instruction` call (covered by our dispatch exhaustiveness theorem). We will state and prove the dispatch exhaustiveness theorem at the single-Pool-call level AND show how it lifts to transactions with at most one vault-touching instruction (and to instruction-level sequences if multi-instruction txs are flattened).

### Finding 3 (Boundary / Pre-Init / Overflow Details)

1. **Terminal host in `process_instruction` vs `OracleNativeTxClass` (`M-F1-1`)**: `processor.dispatch_pool_instruction_v1` (`AspisX2/Funs.lean:32613`) dispatches `ASQ8` to `pair_forest.process_pair_forest_terminal_v1` (`:29207-29220`), which instantiates `process_pair_forest_terminal_with_host_v1` with `SolanaPairForestTerminalHostV1` (`:26136`, invoking opaque `account_write.invoke_for_return_data_v1` at `:24316`). `NativeObservedTxClass` is polymorphic in `hostInst` and matches `SolanaPairForestTerminalHostV1` directly. Lifting to `OracleNativeTxClass` (which uses `oracleTerminalHost dc lc H`) requires the explicit CPI boundary runtime hypothesis (`M-F1-1`: the Pool's `invoke_for_return_data_v1` runs `AspisX1`'s `Stage2.entry (finish (dig H))` on the snapshotted 7 accounts and Pool-encoded request bytes).
2. **`AS8I` before vs after vault initialization**: Before `NativeVaultShape program_id (before vaultKey)` holds (i.e. when `(before vaultKey).copied_owner = system_program`), `AS8I` native initialize (`initialize_native_vault_account`, `:31199-31240`) creates/funds `vaultKey` and assigns `owner := program_id`, changing `vaultKey` outside the 7 post-init classes. Once `NativeVaultShape program_id (before vaultKey)` holds (and `program_id ≠ system_program`), `plan_native_vault_initialization` (`:31651-31688`) returns `VaultPreparationV1.InitializedEmpty` and `initialize_native_vault_account` (`:31210-31214`) is an immediate no-op (`nonVaultTx`).
3. **Aliased `dest_account = payout_account` u64 overflow in `nativeWithdrawFee`**: `plan_terminal_fee_after_withdrawal_v1` (`:28356-28390`) re-checks vault underflow and rent-min after the withdrawal, but does not re-check `(before dest).lamports + wplan.amount + fplan.amount < 2^64` when `dest_account.key = payout_account.key`. In Rust (`account_write.rs:55-58`), `transfer_lamports_v1` enforces `checked_add` on the destination at runtime; since `transfer_lamports_v1` is opaque in Lean, `transferLamportsPoolFnV2` (`NativeSolRuntimeBoundaryV2.lean:92`) takes non-overflow as a precondition rather than inferring it from `transfer_lamports_v1 = .ok (.Ok ())`. Our runtime hypothesis for `transfer_lamports_v1` includes the `checked_add` no-overflow postcondition of `account_write::transfer_lamports_v1` (`account_write.rs:55-58`), discharging the alias bound in `nativeWithdrawFee`.

### Finding 4 (Round 5 — Over-Quantification Bug in Round 4's `UnsignedCopyTwoVaultReadback`, Proved Unsatisfiable and Repaired)

- **Where**: Round 4's `UnsignedCopyTwoVaultReadback` (`E2ERuntimeFaithfulVaultEffect.lean:208-245` before Round 5 fix; preserved verbatim as `UnsignedCopyTwoVaultReadback_Round4` in `E2ENativeDepositNonVacuity.lean:688-725`).
- **Bug**: Round 4's `UnsignedCopyTwoVaultReadback` quantified universally over ALL `infos : Array AccountInfo 3#usize` such that `account_write.invoke_copy_two_v1 nplan1.instruction (Array.to_slice infos) 0#usize 1#usize = .ok (.Ok (source_after, vault_after))`, WITHOUT pinning `infos` to `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts` (and without pinning `rent` to `env.rent`).
- **Why it is FALSE on real Solana**: In `programs/aspis-pool/src/account_write.rs:113-143`, `invoke_copy_two_v1(ix, account_infos, 0, 1)` calls `solana_program::program::invoke(ix, account_infos)` and copies `(account_infos[0], account_infos[1])`. Real Solana `program::invoke` matches accounts by **pubkey**, not slice index, so calling `invoke_copy_two_v1` on the permuted slice `[vault, source, system]` (`PermutedDepositInfos6 a`) STILL succeeds and copies `source` (whose `copied_owner = system_program::id() ≠ program_id`) as the 2nd component `vault_after`. Round 4's unconstrained `UnsignedCopyTwoVaultReadback` then forces `u transferIx [vault, source, system] stEntry vaultKey = postSource` (owner `sysId`), directly contradicting adopted `PoolCpiOwnerWriteRow` (which forces owner `program_id`). Round 4 missed this because its 15-account witness was an `ASQ8` withdrawal, discharging `UnsignedCopyTwoVaultReadback` vacuously via `ASQ8 ≠ AS8D`.
- **Machine-checked counterexample & repair**:
  - Counterexample proved in `round4_unconstrained_readback_unsatisfiable` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:734`).
  - Repaired `UnsignedCopyTwoVaultReadback` (`proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-261`) pins `rent` to `env.rent = .ok (.Ok rent)`, `native_accounts` to `accounts[token_start .. token_start + 3]`, and `infos` to `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts = .ok (.Ok infos, back)` (already in scope in `faithful33_deposit_sync` at `:2268`).
  - Discharged **NON-VACUOUSLY** on a real 6-account `AS8D` native deposit (`Entry6 a`, `is_native_sol_identity_v1 = true`, `load_deposit_inputs_v1 = .ok (.Ok inputs)`, `dep = 2`, `vault: 890_880 → 2_890_880`, `source: 10_005_000 → 10_000_000 → 8_000_000`) in `faithfulPoolVaultBundle_nonvacuous_deposit6` (`:855`), `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6` (`:1439`), and `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` (`:1624`).

---

## 1. Pool Entrypoint and Instruction Dispatch Table (from `AspisX2/Funs.lean`)

All line numbers refer to `proofs/extracted/pool-v2-notes/src/AspisX2/Funs.lean` (sha256 `b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708`).

### Pre-dispatch gates (`processor.process_instruction`, `:32634-32668`)

1. Clears return data via `solana_program.program.set_return_data []` (`:32640-32641`; no account effect).
2. Calls `processor.runtime_stack_height_v1` (`:32642`) and `processor.require_transaction_level_invocation_v1` (`:32505-32519`, called at `:32643`): rejects any nested CPI (`height ≠ TRANSACTION_LEVEL_STACK_HEIGHT`) with `CpiInvocationForbidden` (proved in `AspisVaultNestedResult15.lean:12`, `nested_not_success15`).
3. Rejects `Slice.len instruction_data < 4#usize` (`:32647-32651`) with `ProgramError.InvalidInstructionData`.
4. Calls `processor.dispatch_pool_instruction_v1` (`:32523-32629`, called at `:32654`) on the 4-byte prefix `magic = instruction_data[..4]`. Returns `.ok (.Ok ())` if and only if `dispatch_pool_instruction_v1` returns `.ok (.Ok (.Ok ()))` (`:32656-32664`).

### Complete inventory of `transfer_lamports_v1` and `write_account_data_v1` call sites in `AspisX2/Funs.lean`

- **`account_write.transfer_lamports_v1` (ONLY 3 sites in the entire program)**:
  1. `pair_forest.settle_terminal_withdrawal_v1` (`:26528`) — native SOL withdrawal: `accounts[token_start] → accounts[token_start + 1]`, amount `wplan.amount = pub.amount * 10^6`.
  2. `pair_forest.settle_terminal_fee_v1` (`:26590`) — native SOL fee with withdrawal (`withdrawal = true`): `accounts[token_start] → accounts[token_start + 2]`, amount `fplan.amount = pub.fee_amount * 10^6`.
  3. `pair_forest.settle_terminal_fee_v1` (`:26595`) — native SOL fee on private transfer (`withdrawal = false`): `accounts[token_start] → accounts[token_start + 1]`, amount `fplan.amount = pub.fee_amount * 10^6`.
- **`account_write.write_account_data_v1` (ONLY 5 functions, ALL requiring non-zero data length `> 0`, so NONE can write a 0-byte `NativeVaultShape` account)**:
  1. `pair_forest.write_initialize_accounts_v1` (`:29617, 29630, 29639, 29648, 29657, 29667, 29677, 29687, 29697`) — writes `master` (384 bytes) and `lanes[0..7]` (768 bytes each), gated by `initialize_writes_fit_v1` (`:29607`).
  2. `pair_forest.write_checkpoint_accounts_v1` (`:32202, 32208`) — writes `checkpoint` (192 bytes) and `master` (384 bytes), gated by `write_range_fits_v1` (`:32187, 32195`).
  3. `pair_forest.write_deposit_accounts_v1` (`:19648`) + `write_root_page_v1` (`:19501, 19505, 19510, 19516`) — writes `lane` (768 bytes) and `root_history_page` (`> 0` bytes), gated by `write_range_fits_v1` / `root_page_write_fits_v1` (`:19641, 19644`).
  4. `pair_forest.write_terminal_accounts_v1` (`:26684, 26691`) + `write_root_page_v1` (`:26687`) — writes `lane` (768 bytes), `root_history_page` (`> 0` bytes), and `nullifier_marker` (208 bytes), gated by `write_range_fits_v1` / `root_page_write_fits_v1` (`:26669, 26672, 26678`).

### Dispatch Table (All Tags and Sub-Branches of `processor.dispatch_pool_instruction_v1`)

Precondition for the initialized-vault state: `NativeVaultShape program_id (before vaultKey)` (`owner = program_id`, `data = []`), `0 < rentMin ≤ (before vaultKey).copied_lamports.val`, `program_id ≠ system_program`, `program_id ≠ LEGACY_SPL_TOKEN_PROGRAM_ID`, `program_id ≠ native_loader`.

| Tag (4 bytes) | Dispatch site (`AspisX2/Funs.lean`) | Handler & Sub-branch | Vault (`vaultKey`) Effect | Mapped Constructor (`NativeObservedTxClass`) | `(dep, wit)` |
|---|---|---|---|---|---|
| `AS8I` `[65, 83, 56, 73]` | `:32536-32553` | `process_pair_forest_initialize_with_runtime_v1` (`:31932`), **Native** (`is_native_initialize_instruction_v1 = true`, `:31939-31947` → `process_pair_forest_native_initialize_with_runtime_v1`, `:31844`) | `master`/`lanes` use `plan_fresh_program_pda` (`exact_bytes > 0`, `:17760`); `payer`/`sys` require `owner = system_program`/`native_loader` (`:18807`); `vault` (`accounts[9]`) runs `plan_native_vault_initialization` (`:31615-31695`) → when `owner = program_id ≠ system_program`, returns `InitializedEmpty` (`:31677-31684`) → `initialize_native_vault_account` (`:31210-31214`) is a **no-op**. **Zero lamport/data/owner change to `vaultKey`** (post-init; see Finding 3.2 for pre-init). | `nonVaultTx` | `(0, 0)` |
| `AS8I` `[65, 83, 56, 73]` | `:32536-32553` | `process_pair_forest_initialize_with_runtime_v1` (`:31932`), **SPL** (`is_native_initialize_instruction_v1 = false`, `:31955-32060`) | `master`/`lanes` (`exact_bytes > 0`), `vault` (`plan_vault_initialization`, `:30862-30943`: requires `owner = system_program` or `token_program`), `mint`/`token_program`/`payer`/`sys` cannot be `vaultKey`. **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| `AS8C` `[65, 83, 56, 67]` | `:32557-32574` | `process_pair_forest_checkpoint_with_runtime_v1` (`:32259`) | Only CPI is `create_checkpoint_account_if_needed_v1` (`:32100`, `payer` system-owned → `checkpoint` `exact_bytes = 192 > 0`); only writes are `write_checkpoint_accounts_v1` (`:32173`, `checkpoint` 192 B and `master` 384 B). Zero `transfer_lamports_v1`. **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| `AS8D` `[65, 83, 56, 68]` | `:32578-32595` | `process_pair_forest_deposit_with_runtime_v1` (`:21757`), **Native** (`is_native = true`, `:21773`), `plan.vault = vaultKey` | `prepare_deposit_writable_page_v1` (`:19031`) only funds a `> 0`-byte page from system-owned `source`; `settle_deposit_transfer_v1` (`:20473-20501`) invokes `system_instruction::transfer(source, vaultKey, amount * 10^6)` (`:20704`) and checks exact delta; `write_deposit_accounts_v1` (`:19618`) writes `lane`/`page` (`> 0` B). **Vault lamports `+ amount * 10^6`, owner/data unchanged.** | `nativeDeposit` | `(inputs.amount.val, 0)` |
| `AS8D` `[65, 83, 56, 68]` | `:32578-32595` | `process_pair_forest_deposit_with_runtime_v1` (`:21757`), **Native** (`is_native = true`), `plan.vault ≠ vaultKey` | System transfer targets `plan.vault ≠ vaultKey` from system-owned `source ≠ vaultKey`; page/lane writes have `> 0` B. **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| `AS8D` `[65, 83, 56, 68]` | `:32578-32595` | `process_pair_forest_deposit_with_runtime_v1` (`:21757`), **SPL** (`is_native = false`, `:21467-21496`, `:20444-20472`) | Only SPL Token `TransferChecked` CPI (on SPL token accounts owned by `LEGACY_SPL_TOKEN_PROGRAM_ID`) + `> 0`-byte page/lane creation & writes. Zero `transfer_lamports_v1`. **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| `ASQ8` `[65, 83, 81, 56]` | `:32599-32627` | `process_pair_forest_terminal_v1` (`:29207` → `process_pair_forest_terminal_with_host_v1`, `:29122`), **Native**, `.Withdrawal pub`, `has_fee = false`, `vault.key = vaultKey` | `settle_terminal_withdrawal_v1` (`:26528`) calls `transfer_lamports_v1(vaultKey, dest, pub.amount * 10^6)` (`dest.owner = system_program`, `dest ≠ vaultKey`); `fee_plan = none`; `write_terminal_accounts_v1` (`:26636`) writes `lane`/`page`/`marker` (`> 0` B). **Vault lamports `- pub.amount * 10^6`, owner/data unchanged, `≥ rentMin`.** | `nativeWithdraw` *(subject to Finding 1 vault-key projection & Finding 3.1 host bridge)* | `(0, pub.amount.val)` |
| `ASQ8` `[65, 83, 81, 56]` | `:32599-32627` | `process_pair_forest_terminal_v1`, **Native**, `.PrivateTransfer pub`, `has_fee = true` (`withdrawal = false`), `vault.key = vaultKey` | `withdrawal_plan = none`; `settle_terminal_fee_v1` (`:26595`) calls `transfer_lamports_v1(vaultKey, payout, pub.fee_amount * 10^6)` (`payout.owner = system_program`, `payout ≠ vaultKey`); writes `lane`/`page`/`marker`. **Vault lamports `- pub.fee_amount * 10^6`, owner/data unchanged, `≥ rentMin`.** | `nativeTransferFee` *(subject to Finding 1 & Finding 3.1)* | `(0, pub.fee_amount.val)` |
| `ASQ8` `[65, 83, 81, 56]` | `:32599-32627` | `process_pair_forest_terminal_v1`, **Native**, `.Withdrawal pub`, `has_fee = true` (`withdrawal = true`), `vault.key = vaultKey` | `settle_terminal_withdrawal_v1` (`:26528`) calls `transfer_lamports_v1(vaultKey, dest, pub.amount * 10^6)` AND `settle_terminal_fee_v1` (`:26590`) calls `transfer_lamports_v1(vaultKey, payout, pub.fee_amount * 10^6)`; writes `lane`/`page`/`marker`. **Vault lamports `- (pub.amount + pub.fee_amount) * 10^6`, owner/data unchanged, `≥ rentMin`.** | `nativeWithdrawFee` *(subject to Finding 1, Finding 3.1 & Finding 3.3)* | `(0, pub.amount.val + pub.fee_amount.val)` |
| `ASQ8` `[65, 83, 81, 56]` | `:32599-32627` | `process_pair_forest_terminal_v1`, **Native**, `.PrivateTransfer pub`, `has_fee = false` (`withdrawal = false`) | `withdrawal_plan = none`, `fee_plan = none` (proved in `native_private_transfer_no_fee_entrypoint`, `AspisNativeTerminalEntrypoints.lean:553`). Zero `transfer_lamports_v1`; marker creation uses system-owned `payer` → 208 B `marker`; verifier CPI passes 7 read-only accounts; writes `lane`/`page`/`marker`. **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| `ASQ8` `[65, 83, 81, 56]` | `:32599-32627` | `process_pair_forest_terminal_v1`, **Native**, `vault.key ≠ vaultKey` | `transfer_lamports_v1` debits `vault.key ≠ vaultKey` and credits `dest`/`payout` with `owner = system_program ≠ program_id` (so `dest, payout ≠ vaultKey`). **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| `ASQ8` `[65, 83, 81, 56]` | `:32599-32627` | `process_pair_forest_terminal_v1`, **SPL** (`is_native = false`, all 4 `(public, has_fee)` combinations) | Only SPL Token `TransferChecked` CPIs (`:26484-26523`, `:26557-26583`) + marker creation + verifier read-only CPI + `lane`/`page`/`marker` writes. Zero `transfer_lamports_v1`. **Zero change to `vaultKey`.** | `nonVaultTx` | `(0, 0)` |
| Any other magic or `len < 4` | `:32648-32651`, `:32628-32629` | Rejected directly with `Err InvalidInstructionData` | Cannot return `.ok (.Ok ())`. In a transaction, aborts and rolls back. | `failedTx` | `(0, 0)` |

---

## 2. Target Lean Statements to Prove (Under `proofs/end-to-end/`)

### 2.1 Pure Pool-Code Dispatch Exhaustiveness (Zero Runtime Assumptions on Vault Mutation)

Over the translated entrypoint `AspisX2.processor.process_instruction` (`AspisX2/Funs.lean:32634`), prove:

```lean
inductive PoolDispatchBranch
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (data : Slice U8) : Prop where
  | initialize (rent : AspisX2.solana_rent.Rent)
      (hTag : magic4 data = AS8I)
      (hOk : AspisX2.pair_forest.process_pair_forest_initialize_with_runtime_v1
        SolanaPoolCpiRuntimeV1Inst program_id accounts data rent () = .ok (.Ok (), ()))
  | checkpoint (rent : AspisX2.solana_rent.Rent)
      (hTag : magic4 data = AS8C)
      (hOk : AspisX2.pair_forest.process_pair_forest_checkpoint_with_runtime_v1
        SolanaPoolCpiRuntimeV1Inst program_id accounts data rent () = .ok (.Ok (), ()))
  | deposit (rent : AspisX2.solana_rent.Rent)
      (inputs : AspisX2.pair_forest.DepositInputsV1) (is_native : Bool)
      (hTag : magic4 data = AS8D)
      (hOk : AspisX2.pair_forest.process_pair_forest_deposit_with_runtime_v1
        SolanaPoolCpiRuntimeV1Inst program_id accounts data rent () = .ok (.Ok (), ()))
      (hLoad : AspisX2.pair_forest.load_deposit_inputs_v1 program_id accounts data = .ok (.Ok inputs))
      (hNat : AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native)
  | terminal (slot : U64) (rent : AspisX2.solana_rent.Rent)
      (inputs : AspisX2.pair_forest.TerminalInputsV1) (is_native : Bool)
      (hTag : magic4 data = ASQ8)
      (hOk : AspisX2.pair_forest.process_pair_forest_terminal_v1
        SolanaPoolCpiRuntimeV1Inst program_id accounts data slot rent () = .ok (.Ok (), ()))
      (hLoad : AspisX2.pair_forest.load_terminal_inputs_v1 program_id accounts data = .ok (.Ok inputs))
      (hNat : AspisX2.vault.is_native_sol_identity_v1 inputs.master.identity = .ok is_native)

theorem process_instruction_dispatch_exhaustive
    (program_id : solana_pubkey.Pubkey)
    (accounts : Slice AspisX2.solana_account_info.AccountInfo)
    (data : Slice U8)
    (hOk : AspisX2.processor.process_instruction program_id accounts data = .ok (.Ok ())) :
    PoolDispatchBranch program_id accounts data
```

Then refine every branch by per-instruction lemmas:
1. **`initialize_no_vault_debit_or_write`**: For `AS8I` (both native and SPL branches), given `NativeVaultShape program_id (before vaultKey)` and `program_id ≠ system_program, token_program`, `initialize_native_vault_account` takes the `InitializedEmpty` no-op branch (`:31210-31214`) and no `transfer_lamports_v1` / vault CPI / vault `write_account_data_v1` occurs on `vaultKey`.
2. **`checkpoint_no_vault_debit_or_write`**: For `AS8C`, zero `transfer_lamports_v1` calls exist, and every CPI / `write_account_data_v1` targets only `payer` (`owner = system_program`), `checkpoint` (`192 > 0` bytes), or `master` (`384 > 0` bytes) — never `vaultKey`.
3. **`deposit_vault_effect_cases`**: For `AS8D`, either (a) `is_native = true ∧ plan.vault = vaultKey` (matching `native_deposit_entrypoint_layer1`, `dep = inputs.amount.val, wit = 0`), or (b) `is_native = true ∧ plan.vault ≠ vaultKey` (no touch on `vaultKey`), or (c) `is_native = false` (SPL deposit only; no touch on `vaultKey`).
4. **`terminal_vault_effect_cases`**: For `ASQ8`, splits exhaustively into:
   - `is_native = true`, `.Withdrawal pub`, `has_fee = false`, `vault.key = vaultKey` → `nativeWithdraw` (`dep = 0, wit = pub.amount.val`);
   - `is_native = true`, `.PrivateTransfer pub`, `has_fee = true`, `vault.key = vaultKey` → `nativeTransferFee` (`dep = 0, wit = pub.fee_amount.val`);
   - `is_native = true`, `.Withdrawal pub`, `has_fee = true`, `vault.key = vaultKey` → `nativeWithdrawFee` (`dep = 0, wit = pub.amount.val + pub.fee_amount.val`);
   - `is_native = true`, `.PrivateTransfer pub`, `has_fee = false` → both plans `none` (no vault transfer; `nonVaultTx`);
   - `is_native = true`, `vault.key ≠ vaultKey` → debits `vault.key ≠ vaultKey`, credits `owner = system_program ≠ program_id` (no touch on `vaultKey`; `nonVaultTx`);
   - `is_native = false` → SPL plans only, zero `transfer_lamports_v1` (no touch on `vaultKey`; `nonVaultTx`).

### 2.2 Transaction-Level Exhaustiveness Theorem (Pool Code + Explicit Named Runtime Hypotheses)

```lean
-- Every transaction t (committed or aborted) satisfying the named runtime execution
-- hypotheses (Section 3) falls into one of the 7 constructors of VaultProjectedNativeTxClass
-- (and, if additionally single-vault-effect whole-state equality holds, NativeObservedTxClass)
-- for the exact (dep, wit) determined by the Pool instruction (or (0, 0) otherwise).
theorem tx_exhaustiveness_vault_projected
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (t : ObservedTransaction13)
    (hBeforeShape : NativeVaultShape program_id (t.1.before vaultKey))
    (hBeforeRent : rentMin ≤ (t.1.before vaultKey).copied_lamports.val)
    (hRuntime : NativeTxRuntimeHypotheses program_id vaultKey rentMin t) :
    ∃ dep wit, VaultProjectedNativeTxClass program_id vaultKey rentMin t dep wit
```

And its oracle-aligned counterpart `tx_exhaustiveness_oracle_projected` (adding the explicit CPI-boundary hypothesis `M-F1-1` linking `SolanaPairForestTerminalHostV1` to `oracleTerminalHost dc lc H` and the single-oracle campaign alignment hypothesis `c = r.context`), yielding the **AFTER** corollary of `native_debits_backed_unaided`.

---

## 3. Separate Named Runtime Hypotheses and Audit of Existing Runtime Rows

What the Pool program (`AspisX2`) CANNOT control is separated cleanly into named runtime hypotheses — NEVER hiding the conclusion (`NativeObservedTxClass` / solvency) inside any runtime row:

| Named Runtime Hypothesis | What It States (Solana / SBF Runtime Fact Only) | Existing Tree Row(s) Covering It | Status / Notes |
|---|---|---|---|
| **R1. `RuntimeAbortedRollback`** | If `t.1.committed = false`, then `t.1.rolledBack vaultKey = t.1.before vaultKey` (aborted transactions roll back state; a Pool-owned PDA cannot be fee payer). | `AspisContracts.RuntimeAtomic6` (`AspisStateRuntime6.lean:41`: `committed = false → after = before`); `AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2` fee-payer comment (`NativeSolRuntimeBoundaryV2.lean:61`). | Adopted class (`STATE` round 6); exact match for `failedTx`. |
| **R2. `RuntimeOutsideOwnership`** | If `t.1.committed = true` and `txNoCallTo program_id t.1` (no instruction or CPI invokes the Pool), then `AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2 program_id vaultKey t.1.committed (txNoCallTo program_id t.1) t.1.before t.1.after` holds (only the owner program `program_id` may debit lamports, mutate data, or change owner of a non-zero Pool-owned PDA). | `AspisContracts.SolanaRuntime.nativeVaultOutsideRuleV2` (`NativeSolRuntimeBoundaryV2.lean:144`). | **Already adopted V2 row** in `AspisNativePhysicalSeq.lean`! |
| **R3. `RuntimePoolExecutionOutcome`** | If `t.1.committed = true` and `¬ txNoCallTo program_id t.1`, then every invocation of `program_id` in `t.1.instructions` is a root instruction executing `processor.process_instruction program_id accounts data = .ok (.Ok ())` (no nested CPI to `program_id` can succeed), and (for single-Pool-vault-step transactions — see Finding 2) at most one top-level Pool instruction touches `vaultKey` while all other instructions/preprocessing preserve `vaultKey`. | `AspisContracts.RuntimePoolNestedOutcome15` (`contracts/RuntimePoolNestedOutcome15.lean:24`, named pending, closes nested Pool CPIs via `nested_not_success15`); `AspisContracts.RuntimePoolOutcome3` (`AspisStateRawPoolOutcome4.lean:19`, adopted compiler/translation class); `AspisContracts.RUNTIME_CUSTODY21.preprocess13` (`AspisVaultTransactionSequence13.lean:16`, fee/nonce preprocessing preserves non-System accounts). | **Do NOT rely on `RuntimeFaithful31` (`contracts/RuntimeFaithful31.lean:68`) or `RuntimeFaithfulPool6` (`AspisStateRuntime6.lean:28`)**: the custody lead found `RuntimeFaithful31` **FALSE on native SOL** because `account_write.transfer_lamports_v1` is not in the `Combined30` log! |
| **R4. `RuntimePoolVaultEffect`** | Connects the executed `AspisX2` instruction's actual vault-touching operations (`transfer_lamports_v1` in `settle_terminal_withdrawal_v1` / `settle_terminal_fee_v1`; `invoke_copy_two_v1` System transfer in `settle_deposit_transfer_v1`; absence of any vault transfer/write in `AS8I` post-init, `AS8C`, SPL `AS8D`, SPL `ASQ8`, native no-fee private transfer, and other-vault instructions) to the vault account's pre/post physical state `(t.1.before vaultKey, t.1.after vaultKey)`, using `AccountWriteBoundary.transferLamportsPoolFnV2 post` (`NativeSolRuntimeBoundaryV2.lean:86`), `hBeforeSync`, `hRentEq`, and `transfer_lamports_v1` destination checked-add non-overflow (Finding 3.3). | `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2` (`NativeSolRuntimeBoundaryV2.lean:86`, adopted V2 row); `SolanaRuntime.committedLamportDebitRuleV2` (`:114`, adopted V2 row); `RuntimeCpi.poolSystem` (`contracts/RuntimeCpi_poolSystem.lean:69`); `RuntimeCpi.poolTokenTransferChecked` (`contracts/RuntimeCpi_poolTokenTransferChecked.lean:77`); `RuntimeCpi_S2TrustedSdkBorrow.copyTwoData` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_copyTwoData.lean:20`). | Replaces the broken `RuntimeFaithful31` on native SOL with vault-key-projected effect semantics directly matching `transferLamportsPoolFnV2` and the System/SPL CPI boundaries. |
| **R5. `RuntimePoolVerifierCpi` (`M-F1-1`) + Single-Oracle Campaign Alignment** *(for the E2E soundness join only)* | For every committed `ASQ8` terminal call, the Pool's `SolanaPairForestTerminalHostV1` CPI (`account_write.invoke_for_return_data_v1`) executes `AspisX1`'s `Stage2.entry (Stage2.finish (dig H))` on the snapshotted 7 accounts and Pool-encoded request bytes (matching `oracleTerminalHost dc lc H`), and the resulting verifier `EntryContext` is the adversary's `i`-th campaign submission `runs[i].context` under one shared oracle `H`. | `M-F1-1` (`E2E-SCOPE.md:301`); `oracleVerifier_eq_stage2_owned_at_Hreal` (`E2ENativeDebitsJoin.lean:135`); `RuntimeSha256Value.digest` (`contracts/RuntimeSha256Value_digest.lean:12`). | Explicit CPI boundary assumption + experiment modelling choice (same as in `E2ENativeDebitsJoin.lean`). |
| **SDK / Distinctness rows** | `PubkeyNeContract`, `PubkeyEqContract`, `VecIsEmptyContract`, plus `program_id ≠ system_program`, `program_id ≠ LEGACY_SPL_TOKEN_PROGRAM_ID`, `program_id ≠ native_loader` (standard deployed-program distinctness). | `PubkeyNeContract`, `PubkeyEqContract`, `VecIsEmptyContract` (already carried by `NativeObservedTxClass` in `AspisNativePhysicalSeq.lean`). | Standard SDK / deployment facts. |

---

## 4. Planned BEFORE / AFTER Statements for the Native Join Corollary

- **BEFORE (`AspisE2E.NativeJoin.native_debits_backed_unaided`, `proofs/end-to-end/E2ENativeDebitsJoin.lean:1145-1169`)**:
  Takes `hAligned : ∀ H, NativeCampaignAligned dc lc H program_id vaultKey rentMin (ts H) (deltas H) (campaignRuns D d adv k H)`, which ASSUMES by fiat that every transaction in `ts H` already carries an `OracleNativeTxClass` witness (including the unproved class-membership choice and Finding 1's whole-state `t.1.after = post ... t.1.before`).
- **AFTER (`AspisE2E.Exhaustiveness.native_debits_backed_unaided_exhausted`, new module under `proofs/end-to-end/`)**:
  **Removes** the `OracleNativeTxClass` / `NativeObservedTxClass` class-membership hypothesis completely! Instead, it takes ONLY:
  1. The two remaining verifier contract rows (`ContractAny`, `ContractReserve`), unaided adversary budget `(Q, k)` (`1 ≤ k`, `ownReads ≤ Q`), initialized vault (`hRentPos`, `hInitShape`, `hInitRent`), and `Transactions13`;
  2. The explicit named **runtime execution hypotheses** (R1–R5 + SDK/distinctness rows above) describing how Solana executes each transaction `t ∈ ts H` against the Pool's literal translated entrypoint `AspisX2.processor.process_instruction` (never assuming which class `t` falls into, and fixing Finding 1 by using vault-key projection `t.1.after vaultKey = post ... vaultKey` instead of false whole-state equality!).
  From those runtime hypotheses and the Pool's translated entrypoint `processor.process_instruction`, our exhaustiveness theorem **derives** `(deltas H)` and proves the identical conclusion: deterministic Native SOL vault conservation (`NativeVaultShape`, `rentMin ≤ lamports`, `NativeAdditiveSolvencyConclusion`) AND failure mass `≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100` (plus the unabsorbed `+ kappa (Q + k * 1111)` form).

---

## 5. Round 4 Update — R4 Derived from Adopted `RuntimeFaithfulPool33` and R3 Removed

In Round 4 (`E2EForeignPoolCpis.lean`, `E2ERuntimeFaithfulVaultEffect.lean`, `E2ENativeFaithfulJoin.lean`), BOTH **R4** (`RuntimePoolVaultEffect`) and **R3** (single-Pool-vault-step transaction restriction) are eliminated:

### 5.1 Deriving R4 as a Theorem from `AspisContracts.RuntimeFaithfulPool33`

- **Source of `RuntimeFaithfulPool33`**: `proofs/sequence-invariants/PoolInvocationEnv7.lean:444-465` (brought from `archive/codex/ds-inv-20261208` commit `7f7ddd1594d`, along with `PoolCombinedNative32.lean`, `PoolDispatchAndInit6.lean`, and `PoolNativeLamportBounds32.lean`, mechanically rebased to the 9 Dec `AspisX2` pin).
- **Owner adoption text & conditions (9 Dec 2026, `gm-dsinv8`)**:
  > `RuntimeFaithfulPool33` (adopted 9 Dec 2026 with conditions): for a successful top-level Pool invocation, on which every logged write and lamport transfer answered `Ok` (lemma `AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok`, `PoolInvocationEnv7.lean:2027`), the accounts afterwards equal the in-order fold (`effect32`) of the logged CPIs, data writes and direct lamport transfers from the accounts before; nothing else changes any account. The non-vacuity theorems show the hypotheses are consistent; that real Solana satisfies this row is what the adoption asserts.
- **Field-by-field derivation (`runtimePoolVaultEffect33_of_faithful33`, `E2ERuntimeFaithfulVaultEffect.lean:3570`)**:

| R4 Field | Round 4 Status | Theorem / Exact Missing Fact |
|---|---|---|
| `hRow` | Already-adopted row | `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2` (`NativeSolRuntimeBoundaryV2.lean:86`). |
| `hWithdrawSync` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_withdraw_sync` (`E2ERuntimeFaithfulVaultEffect.lean:1452`). |
| `hTransferFeeSync` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_transfer_fee_sync` (`E2ERuntimeFaithfulVaultEffect.lean:1595`). |
| `hWithdrawFeeSync` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_withdraw_fee_sync` (`E2ERuntimeFaithfulVaultEffect.lean:1742`); Finding 3.3 alias-overflow guard vacuously discharged (`False.elim`) by `unique_accounts_disjoint`. |
| `hDisjointPreserves` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_disjoint_nondebiting` (`:3301`, `NonDebitingVaultTransition` for all 8 `PoolVaultDisjointCall` cases using `E2EForeignPoolCpis.{initialize,checkpoint,deposit}_cpis_foreign` + adopted `PoolCpiOwnerWriteRow` + `poolFrame12`); plus exact equality `root.post vaultKey = root.pre vaultKey` on `terminalNoFeeTransfer` & `terminalOtherNativeVault` (`faithful33_disjoint_terminal_exact`, `:3067`). |
| `hDepositSync` | **Non-debiting PROVED; exact post-state needs Missing Fact #1** | Without any readback row, `faithful33_deposit_nondebiting_without_readback` (`:1930`) proves `NonDebitingVaultTransition` (zero debit). Exact `root.post vaultKey = vault_after` (`faithful33_deposit_sync`, `:1961`) requires **Missing Fact #1 (`NOT-YET-ADOPTED` in `contracts/`)**: `UnsignedCopyTwoVaultReadback` (`E2ERuntimeFaithfulVaultEffect.lean:208`, unsigned 2-account CPI read-back counterpart of adopted `RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt`, `contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean:11`). |
| `hBeforeSync` | **Does NOT follow from `RuntimeFaithfulPool33` alone; PROVED from `EntryLamports` + Missing Fact #2** | `faithful33_before_sync` (`:327`) proves it in 2 lines from adopted `AspisContracts.EntryLamports` (`contracts/EntryLamports.lean:11`) + **Missing Fact #2 (`NOT-A-ROW` standalone file in `contracts/`)**: `PoolLamportsCarried` (`PoolNativeLamportBounds32.lean:30`). |
| `hRentEq` | **Does NOT follow from `RuntimeFaithfulPool33`** | **Missing Fact #3 (`NOT-A-ROW` in `contracts/`)**: `ClusterRentMinAt` (`E2ERuntimeFaithfulVaultEffect.lean:249`: `Rent::minimum_balance rent 0 ≥ rentMin`). |

### 5.2 Removing R3 ("At Most One Vault-Touching Top-Level Instruction")

- **YES — R3 CAN BE REMOVED AND IS REMOVED**: `native_debits_backed_unaided_exhausted_faithful_multiIx` (`E2ENativeFaithfulJoin.lean:1037`) and `native_debits_backed_unaided_exhausted_faithful_multiIx_with_kappa` (`:1098`) lift BOTH physical Native SOL vault conservation AND per-debit verifier backing over each committed transaction's ordered list of top-level instructions `t.1.instructions : List Execution21` (`Thread21`), preserving the exact bounds `((Q : ℚ) + (k : ℚ)) / 2^100` and `+ kappa (Q + k * 1111)` with **zero** single-Pool-vault-step restriction.
- For direct BEFORE/AFTER comparison against Round 3, `native_debits_backed_unaided_exhausted_faithful` (`:576`) and `_with_kappa` (`:655`) also provide the 1-to-1 single-step replacement with R4 replaced by `RuntimeFaithfulPool33`.

---

## 6. Opaque SDK / Runtime Hypothesis Audit of Non-Vacuity Theorems (`ADOPTED ROW` vs `NOT-A-ROW`)

All three 15-account non-vacuity theorems —
- **(A)** `runtime_tx_model_nativeWithdraw_nonvacuous_real15` (`proofs/end-to-end/E2ENativeWithdrawNonVacuity.lean:764`),
- **(B)** `native_debits_backed_unaided_exhausted_nonvacuous_real15` (`proofs/end-to-end/E2ENativeWithdrawNonVacuity.lean:1083`), and
- **(C)** `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15` (`proofs/end-to-end/E2ENativeFaithfulJoin.lean:1173`)

— are **non-vacuous RELATIVE TO the listed SDK rows** (and the `NOT-A-ROW` opaque-evaluation premises below). Every single opaque SDK/runtime hypothesis of (A), (B), and (C) is audited below:

| Parameter | Opaque SDK / Runtime Call(s) | In | Status & Adopted Row (`name`, `file:line`, concrete args) or `NOT-A-ROW` |
|---|---|---|---|
| `ContractAny` | `AspisX1.core.iter.traits.iterator.Iterator.any.default` | B, C | **ADOPTED ROW**: `AspisContracts.CoreIteratorAny.chunksExactU8` (`contracts/CoreIteratorAny_chunksExactU8.lean:21`), passed directly. |
| `ContractReserve` | `AspisX1.alloc.vec.Vec.try_reserve_exact` | B, C | **ADOPTED ROW**: `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` (`contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean:23`), passed directly. |
| `eqRow` | `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | A, B, C | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyEq` (`contracts/SdkTypeModels_poolPubkeyEq.lean:10`), passed directly. |
| `bytesRow` | `Pubkey.to_bytes`, `Pubkey.new_from_array` | A, B, C | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyBytes` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:9`), passed directly. |
| `clone` | `AccountInfo.Insts.CoreCloneClone.clone` | C | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` (`contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean:11`), passed directly. |
| `metas` | `AccountMeta.new`, `AccountMeta.new_readonly` | C | **ADOPTED ROW**: `AspisContracts.SdkInstructionBuilders.poolAccountMeta` (`contracts/SdkInstructionBuilders_poolAccountMeta.lean:9`), passed directly. |
| `builders` | System instruction builders (`create_account*`, `transfer`, `allocate*`, `assign*`) & `system ≠ token` | C | **ADOPTED ROW BUNDLE**: `SystemBuilders12` (`AspisVaultPoolFold12.lean:13`) = 7 adopted `AspisContracts.SdkInstructionBuilders.pool*` rows (`contracts/SdkInstructionBuilders_pool*.lean:8`) + adopted `AspisContracts.SdkConstant.poolSystemTokenDistinct` (`contracts/SdkConstant_poolSystemTokenDistinct.lean:8`). |
| `createBoundary` | `account_write.invoke_signed_copy_v1` | C | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15`), at `createExecute`. |
| `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta` | `create_account_with_seed`, `allocate_with_seed`, `assign_with_seed`, `transfer` writable metas | C | **ADOPTED ROWS (4)**: `AspisContracts.SdkInstructionBuilders.{createWithSeedWritable, allocateWithSeedWritable, assignWithSeedWritable, transferWritable}` (`contracts/SdkInstructionBuilders_*Writable.lean:11`), passed directly. |
| `verifierBoundary` | `account_write.invoke_for_return_data_v1` | C | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke` (`contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean:23`), at `invoke`. |
| `borrowCarried` | `AccountInfo.try_borrow_data`, `Ref.deref` | C | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes` (`contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:14`), at `cellBytes`. |
| `hDestBytes` | `Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key` | A, B, C | **INSTANCE OF ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyBytes.2` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:12`) applied at `bytes := pub.destination_token_account` (binding `(a 12).key` to the returned `key`). |
| `hMasterBytes` | `Pubkey.to_bytes (a 0).key = .ok masterBytes` | A, B, C | **INSTANCE OF ADOPTED ROW** *(when `(a 0).key` is constructed from `masterBytes`)*: `AspisContracts.SdkTypeModels.poolPubkeyBytes.2` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:12-13`) at `bytes := masterBytes`; totality of `to_bytes` on an unconstrained arbitrary `Pubkey` is **`NOT-A-ROW`**. |
| `hStackH` | `processor.runtime_stack_height_v1 = .ok stackH` | A, B, C | **INSTANCE OF ADOPTED ROW**: `AspisContracts.RuntimeStackHeight.stackHeightAt` (`contracts/RuntimeStackHeight_stackHeightAt.lean:18`) at `observe := fun _ => processor.runtime_stack_height_v1`, `calls := [eWithdraw]`, `n := 0`, `depth := stackH`. |
| `lamportsCarried` | `AccountInfo.impl.lamports` ↔ `cellLamports` | C | **`NOT-A-ROW`** (defined in `PoolNativeLamportBounds32.lean:30` for `ds-inv`, not a standalone adopted file under `contracts/`). |
| `hSysId` | `solana_sdk_ids.system_program.id = .ok sysId` | A, B, C | **`NOT-A-ROW`** as a standalone existence row (`SdkInstructionBuilders.pool*` in `SystemBuilders12` yields `∃ sys, system_program.id = .ok sys` only conditional on a builder returning `.ok`). |
| `hTokId` | `vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId` | C | **`NOT-A-ROW`** (no standalone constant-evaluation row in `contracts/`). |
| `hLamAll` | `∀ i : Fin 15, AccountInfo.impl.lamports (a i) = .ok (lam0 i)` | A, B, C | **`NOT-A-ROW`** (no row in `contracts/` asserts `AccountInfo.impl.lamports` returns `.ok`). |
| `hSetRetClear`, `hSetRet` | `solana_program.program.set_return_data ... = .ok ()` | A, B, C | **`NOT-A-ROW`** (`RuntimeReturnData.paymentSetWrite` assumes `= .ok ()`, does not assert existence). |
| `hTxLevel` | `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH` | A, B, C | **`NOT-A-ROW`** (`RuntimePoolNestedOutcome15` assumes `= .ok top`, does not assert constant value `1`). |
| `hClockGet`, `hRentGet`, `hRent` | `Clock::get = .ok (.Ok clock)`, `Rent::get = .ok (.Ok rent)`, `Rent::minimum_balance rent 0 = .ok 890880` | A, B, C | **`NOT-A-ROW`** (no sysvar totality or concrete 0-byte rent-minimum row in `contracts/`). |
| `hVEmpty`, `hDEmpty` | `AccountInfo.data_is_empty (a 11) = .ok true`, `AccountInfo.data_is_empty (a 12) = .ok true` | A, B, C | **`NOT-A-ROW`** (no `data_is_empty` evaluation row in `contracts/`). |
| `hTrW` | `account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ())` | A, B, C | **`NOT-A-ROW`** (`transferLamportsPoolFnV2` specifies post-state GIVEN `.ok (.Ok ())`, not success existence). |
| `hAddr` | `vault.native_vault_address_ok_v1 ... = .ok true` | A, B, C | **`NOT-A-ROW`** (calls opaque `Pubkey.create_program_address`). |
| `hCellBytes11`, `hDataVec` | `(cellBytes (a 11).data).val = []` and `∀ i, ∃ v : Vec U8, v.deref = cellBytes (a i).data` | C | **`NOT-A-ROW`** (concrete data-cell realization for `EntryData`). |
| `hLoad`, `hPage`, `hPayer`, `hCarrier`, `hMarkerPlan`, `hMarkerCreate`, `hVerify`, `hWrite` | Composite Pool `ASQ8` handler stages returning `.ok (.Ok ...)` on `Entry15 a` | A, B, C | **`NOT-A-ROW`** (depend on opaque `try_borrow_data`, `create_program_address`, `create_with_seed`, `invoke_signed_copy_v1`, `invoke_for_return_data_v1`, `write_account_data_v1`). |
| `hEncode`, `hC0Data`, `hAcceptH0` | Pool request encoding + concrete accepting `AspisX1` proof witness `bytes0` at oracle `H0` | B, C | **`NOT-A-ROW`** (completeness / witness-existence at `H0`; `F4`). |

*(Note: inside the proofs of (A), (B), (C), the runtime rows `RuntimeFaithfulPool33`, `transferLamportsPoolFnV2`, `poolFrame12`, `PoolCpiOwnerWriteRow` [= `CandidateRuntimePoolOwnerWrite`], `EntryData`, `EntryLamports`, `poolInvokeUnsignedFrame`, `poolInvokeSignedFrame`, `copyOneFrame`, `poolInvokeFrame`, `RuntimeAtomic6`, and `nativeVaultOutsideRuleV2` are all **CONSTRUCTED / PROVED** for the exhibited concrete model `(u0, s0, v0, w0, concreteNativePost, stEntry, stPost, eWithdraw)` rather than taken as extra hypotheses!)*

## 7. Round 5 Update — Real Native Deposit (`AS8D`) Non-Vacuity Audit (`ADOPTED ROW` vs `NOT-A-ROW`)

All three Round 5 6-account native deposit (`AS8D`, `is_native_sol_identity_v1 = true`, `ts = [t]`) non-vacuity theorems —
- **(D)** `faithfulPoolVaultBundle_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:855`),
- **(E)** `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:1439`), and
- **(F)** `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:1624`)

— discharge repaired `UnsignedCopyTwoVaultReadback` (and the rest of `FaithfulPoolVaultBundle`) **NON-VACUOUSLY** (`load_deposit_inputs_v1` actually returns `.ok (.Ok inputs)`, with `uDeposit` genuinely moving `2_000_000` lamports from `a 3` to `a 4` and realizing `VaultProjectedNativeTxClass.nativeDeposit` at `dep = 2, wit = 0`), **non-vacuous RELATIVE TO the listed SDK rows** (and flagged `NOT-A-ROW` opaque premises) below:

| Parameter | Opaque SDK / Runtime Call(s) | In | Status & Adopted Row (`name`, `file:line`, concrete args) or `NOT-A-ROW` |
|---|---|---|---|
| `ContractAny` | `AspisX1.core.iter.traits.iterator.Iterator.any.default` | E, F | **ADOPTED ROW**: `AspisContracts.CoreIteratorAny.chunksExactU8` (`contracts/CoreIteratorAny_chunksExactU8.lean:21`), passed directly. |
| `ContractReserve` | `AspisX1.alloc.vec.Vec.try_reserve_exact` | E, F | **ADOPTED ROW**: `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` (`contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean:23`), passed directly. |
| `eqRow` | `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | D, E, F | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyEq` (`contracts/SdkTypeModels_poolPubkeyEq.lean:10`), passed directly. |
| `bytesRow` | `Pubkey.to_bytes`, `Pubkey.new_from_array` | D, E, F | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyBytes` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:9`), passed directly. |
| `clone` | `AccountInfo.Insts.CoreCloneClone.clone` | D, E, F | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` (`contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean:11`), passed directly (used concretely to prove `DepositInfos6 a = [a 3, a 4, a 5]`). |
| `metas` | `AccountMeta.new`, `AccountMeta.new_readonly` | D, E, F | **ADOPTED ROW**: `AspisContracts.SdkInstructionBuilders.poolAccountMeta` (`contracts/SdkInstructionBuilders_poolAccountMeta.lean:9`), passed directly. |
| `builders` | System builders & `system ≠ token` | D, E, F | **ADOPTED ROW BUNDLE**: `SystemBuilders12` (`AspisVaultPoolFold12.lean:13`) = 7 adopted `AspisContracts.SdkInstructionBuilders.pool*` + adopted `AspisContracts.SdkConstant.poolSystemTokenDistinct`. |
| `createBoundary` | `account_write.invoke_signed_copy_v1` | D, E, F | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15`), at `createExecute`. |
| `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta` | System instruction writable metas | D, E, F | **ADOPTED ROWS (4)**: `AspisContracts.SdkInstructionBuilders.{createWithSeedWritable, allocateWithSeedWritable, assignWithSeedWritable, transferWritable}` (`contracts/SdkInstructionBuilders_*Writable.lean:11`), passed directly. |
| `verifierBoundary` | `account_write.invoke_for_return_data_v1` | D, E, F | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke` (`contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean:23`), at `invoke`. |
| `borrowCarried` | `AccountInfo.try_borrow_data`, `Ref.deref` | D, E, F | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes` (`contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:14`), at `cellBytes`. |
| `hStackH` | `processor.runtime_stack_height_v1 = .ok stackH` | D, E, F | **INSTANCE OF ADOPTED ROW**: `AspisContracts.RuntimeStackHeight.stackHeightAt` (`contracts/RuntimeStackHeight_stackHeightAt.lean:18`) at `observe := fun _ => processor.runtime_stack_height_v1`, `calls := [eDeposit]`, `n := 0`, `depth := stackH`. |
| `lamportsCarried` | `AccountInfo.impl.lamports` ↔ `cellLamports` | D, E, F | **`NOT-A-ROW`** (`PoolNativeLamportBounds32.lean:30`, defined in `ds-inv`, not a standalone adopted file in `contracts/`). |
| `hSysId`, `hTokId` | `system_program.id = .ok sysId`, `LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId` | D, E, F | **`NOT-A-ROW`** (standalone constant-existence rows not in `contracts/`). |
| `hLamAll` | `∀ i : Fin 6, AccountInfo.impl.lamports (a i) = .ok (lam0 i)` | D, E, F | **`NOT-A-ROW`** (totality of `AccountInfo.impl.lamports`). |
| `hCellBytes4`, `hDataVec` | `(cellBytes (a 4).data).val = []` and `∀ i : Fin 6, ∃ v : Vec U8, v.deref = cellBytes (a i).data` | D, E, F | **`NOT-A-ROW`** (concrete data-cell realization for `EntryData`). |
| `hSetRetClear`, `hTxLevel` | `set_return_data empty = .ok ()`, `TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH` | D, E, F | **`NOT-A-ROW`** (syscall totality / constant value `1usize`). |
| `hRentGet`, `hRent` | `Rent::get = .ok (.Ok rent)`, `Rent::minimum_balance rent 0 = .ok 890880#u64` | D, E, F | **`NOT-A-ROW`** (sysvar totality & 0-byte rent-exempt minimum; `Clock::get` is NOT needed). |
| `hVEmpty` | `AccountInfo.data_is_empty (a 4) = .ok true` | D, E, F | **`NOT-A-ROW`** (0-byte native vault PDA). |
| `hVaultPda` | `vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump)` | D, E, F | **`NOT-A-ROW`** (calls opaque `Pubkey.as_ref` and `Pubkey.find_program_address`). |
| `hTransferIx` | `solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx` | D, E, F | **`NOT-A-ROW`** (existence of transfer instruction; `SystemBuilders12` / `transferWritable` are success-only). |
| `hTransferWritableFrom`, `hTransferWritableTo` | `instructionWritable transferIx (a 3).key`, `instructionWritable transferIx (a 4).key` | D, E, F | **`NOT-A-ROW`** (adopted `SdkInstructionBuilders.systemMetasExist33` at `contracts/SdkInstructionBuilders_systemMetasExist33.lean:23-25` gives pubkey occurrence without `is_writable = true`; pinned `solana-system-interface 1.0.0 src/instruction.rs:816-819` uses `AccountMeta::new` with `is_writable = true` for both `from` and `to`). |
| `hClone3`, `hClone4`, `hClone5` | `∃ c b, AccountInfo.clone (a i) = .ok (c, b)` for `i ∈ {3, 4, 5}` | D, E, F | **`NOT-A-ROW`** (totality of `AccountInfo.clone`; adopted `poolAccountInfoClone` specifies `c = a i` GIVEN `.ok`). |
| `hInvoke` | `account_write.invoke_copy_two_v1 transferIx (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter))` | D, E, F | **`NOT-A-ROW`** (concrete System `transfer` CPI execution returning post-copies `sourceAfter` at `8_000_000` and `vaultAfter` at `2_890_880`, owner `program_id`, empty data). |
| `hLoad`, `hPage`, `hWriteDep` | Composite Pool `AS8D` stages (`load_deposit_inputs_v1`, `validate_lane_current_page`, `write_deposit_accounts_v1`) on `Entry6 a` | D, E, F | **`NOT-A-ROW`** (depend on opaque `try_borrow_data`, `data_len`, `write_account_data_v1`). |

*(Inside the proofs of (D), (E), (F), `RuntimeFaithfulPool33`, repaired `UnsignedCopyTwoVaultReadback` [discharged NON-vacuously!], `ClusterRentMinAt`, `transferLamportsPoolFnV2`, `poolFrame12`, `PoolCpiOwnerWriteRow` [= `CandidateRuntimePoolOwnerWrite`], `EntryOwner8`, `EntryData`, `EntryLamports`, `poolInvokeUnsignedFrame`, `poolInvokeSignedFrame`, `copyOneFrame`, `poolInvokeFrame`, `RuntimeAtomic6`, and `nativeVaultOutsideRuleV2` are all **PROVED** for the concrete model `(uDeposit, s0, v0, w0, concreteNativePost, stEntry, stPost, eDeposit)`, with ZERO accepting verifier oracle `H0` needed.)*
