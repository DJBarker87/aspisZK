# Independent Re-Audit of the V1 Legacy SPL Token Soundness Repair (`AUDIT-SPL-3`)

- **Verdict**: **PASS-WITH-SCOPE** (all four blocking and medium findings from `docs/end-to-end/AUDIT-SPL-2.md` (`SPL2-F1` through `SPL2-F4`) and the minor note `SPL2-N1` are closed; all five repaired proposed rows `SPL-R1` through `SPL-R5` are faithful to Agave `4.2.1` and legacy SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` and are recommended **ADOPT**; all nine `E2ESpl*` modules plus the independent probe module `AuditSpl3Indep` recompile from an empty object directory against the pinned objects with zero errors, zero warnings, zero swaps, and exact axiom counts `89` / `114`; subject to the explicit scope conditions and one non-blocking standalone helper bug `SPL3-F1` documented below).
- **Audited branch / commit**: `e2e-spl2` at `ccdfdaeb252` (re-auditing `docs/end-to-end/AUDIT-SPL-2.md` `FAIL`).
- **Baselines**: native-SOL soundness release `0cc6729ce69`; frozen HVZK release pin `1b85fbcc301`.
- **Pinned upstream sources checked directly**:
  - Agave `4.2.1` (`solana-system-program 4.2.1`, `solana-transaction-context 4.2.1`, `solana-program-runtime 4.2.1`), `solana-transaction 4.1.5`, `solana-pubkey 2.4.0`.
  - Legacy SPL Token (`solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`): `program/src/processor.rs`, `interface/src/instruction.rs`, `interface/src/state.rs`.
  - Pinned Aspis Pool Rust source: `programs/aspis-pool/src/account_write.rs`, `programs/aspis-pool/src/processor.rs`, `programs/aspis-pool/src/vault.rs`.
- **Independent probe module**: `proofs/end-to-end/audit/AuditSpl3Indep.lean` (SHA-256 `fe78e259eeb58bbd2c69cc0f0c5990a2ee63d50cfbc138adf0d2c7b495d826f7`; `.olean` SHA-256 `f2cdab65ba301d361c5c788414e98e3f97c0e4d53da4a3e988838ec682709ddc`; compiled in `10.38 s`, `7,015,744 KiB` peak RSS, `0` swaps, `0` warnings, `0` `sorryAx`, importing only the eight core `E2ESpl*` modules and `E2ETheoremB6Release`, with zero imports from `E2ESplRepairProbes`, `AuditSplIndep`, or `AuditSpl2Indep`).

---

## Executive Summary and Findings

Every finding reported in `docs/end-to-end/AUDIT-SPL-2.md` (`SPL2-F1`, `SPL2-F2`, `SPL2-F3`, `SPL2-F4`, and `SPL2-N1`) is genuinely closed at `ccdfdaeb252`. Rerunning all three machine-checked refutations from `AuditSpl2Indep.lean` confirms that each counterexample now satisfies the repaired row for the exact mathematical reason required rather than by weakening any failure event. The new genesis-bridge module `proofs/end-to-end/E2ESplGenesisBridge.lean` proves `Initial11`, `Canonical11`, zero initial balance, and post-`AS8I` `SplVaultShape` (including `SafeAuthorityOwner`) directly from the pinned `AspisX2` translation of `AS8I` across both `CreateAndInitialize` and `InitializedEmpty`, and the new headline theorems `theoremA5_SPL_from_as8i_genesis`, `theoremB6_SPL_unified_from_as8i_genesis`, and `theoremB6_SPL_inMemory_from_as8i_genesis` discharge `SplVaultSpecValid` and campaign-start `SplVaultShape` with zero assumed `Initial11`, `Canonical11`, `SplVaultSpecValid`, or `SplVaultShape` hypothesis binders.

Five new independent counterexample attempts and checks (`AuditSpl3Indep.probe5_new1` through `probe5_new5`) found zero soundness failures in `SPL-R1` through `SPL-R5` or in the headline theorems. They surfaced one non-blocking algebraic bug in a standalone helper predicate (`SPL3-F1`, unused by every headline theorem) and three explicit scope boundaries that must remain clear when the owner reviews `SPL-R1` through `SPL-R5` for adoption.

| ID | Severity | Target | Summary | Machine-checked witness |
|---|---|---|---|---|
| **SPL3-F1** | **LOW (Non-blocking; unused by headlines)** | `E2ESplRows.IsOnEd25519CurveY`, `system_program_y_zero_on_ed25519_curve`, `off_curve_y_ne_zero` (`E2ESplRows.lean:162-182`) | `IsOnEd25519CurveY` defines the wrong algebraic curve equation for `y ≠ 0`, omitting the `121666` denominator factor and placing `+ 121665 * x^2 * y^2` on the wrong side. As proved in Lean (`1` axiom `propext`), `IsOnEd25519CurveY 2` holds with an explicit witness even though `y = 2` is off real Ed25519, while real Ed25519 point `(x_r4, 4)` fails the `IsOnEd25519CurveY` equation. In addition, neither lemma connects to `Canonical11`, `Pubkey`, `sv.authority ≠ system`, or Ed25519 private keys; `usesEd25519Lemma = false` across all six headline theorems. | `AuditSpl3Indep.probe5_new5_ed25519_curve_equation_mismatch` |
| **SPL3-S1** | **SCOPE (Documented)** | `SPL-R4` (`NonPoolSplTokenCustodyRow`) | `NonPoolSplTokenCustodyRow` is a deterministic runtime row without an explicit `2^-256` collision term. For a System-owned `sv.authority`, Agave prevents non-Pool roots from signing for `sv.authority` up to 256-bit SHA-256 second-preimage resistance against cross-program PDA collisions (`X ≠ pool`) and `create_with_seed` collisions (`solana-pubkey-2.4.0/src/lib.rs:522-540` domain-separates `PDA_MARKER`). Adopting `SPL-R4` includes that 256-bit SHA-256 PDA non-collision scope (matching native SOL's `NonPoolVaultCustodyRow`) and requires `system = solana_sdk_ids.system_program.id` (enforced by `rows.systemId` in every headline theorem). | `AuditSpl3Indep.probe5_new4_splR4_cross_program_pda_collision_scope` |
| **SPL3-S2** | **SCOPE (Documented)** | `as8i_spl_establishes_full_valid_and_shape`, `*_from_as8i_genesis` | `AS8I` does not pass `sv.authority` as an `AccountInfo`, so the genesis-derived theorems still take four explicit pre-genesis inputs: a committed single-instruction 14-account `AS8I` inside `(fullTs H).take nPre`, `(initTx.1.before sv.authority).copied_owner = system`, `sv.authority ≠ system`, and `sv.authority ≠ incinerator` (concrete deployment check, since the incinerator address is off the Ed25519 curve). | `E2ESplGenesisBridge.lean:1136-1141`, `E2ESplTheoremA5.lean:1002-1019` |
| **SPL3-S3** | **SCOPE (Documented)** | Legacy SPL Token scope (`Tokenkeg` only) | Both the Rust Pool code (`programs/aspis-pool/src/vault.rs`, `processor.rs`) and the Lean theorems cover legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only. Token-2022 accounts and extensions fail closed in Rust and in pinned `AspisX2`, and `SafeAuthorityOwner` excludes Token-2022 from owning `sv.authority`. | `AuditSpl3Indep.probe5_new3a_token2022_authority_excluded_by_splR4`, `probe5_new3b_as8i_rejects_token2022_vault` |
| **SPL3-N1** | **LOW (Doc / witness nits)** | `E2ESplRows.lean:873-888`, `E2ESplDispatchExhaustiveness.lean:26-42`, `E2ESplVaultCustody.lean:20-29,697-699`, `E2ESplNonVacuity.lean:1005-1008` | Several internal docstrings still mention `SystemNonMultisigIx` or `NotTokenMultisig` instead of `SystemSafeOwnerIx` or `SafeAuthorityOwner`. `nonvacuity_theoremA5_SPL_conditional` returns the D4 conjunct (conjunct 5) from `hA5` rather than also forwarding the sharp conjunct 8 (which `theoremA5_SPL_from_as8i_genesis` establishes in the same proof). | Source inspection |

### Summary of Row Recommendations for the Owner

All five rows remain **PROPOSED, NOT ADOPTED** in `docs/end-to-end/SPL-ROWS-PROPOSED.md` pending owner review.

| Row | Lean name | Recommendation | Change since `AUDIT-SPL-2` | Faithfulness on real Agave `4.2.1` + legacy `Tokenkeg` (`3d53b934...`) |
|---|---|---|---|---|
| **SPL-R1** | `SignedCopyTwoCpiReadbackRow32` | **ADOPT** | Extended to cover `account_write.invoke_copy_v1` alongside `invoke_signed_copy_two_v1`. | **True.** Matches Agave `cpi_common` / `update_caller_account` and `programs/aspis-pool/src/account_write.rs:92-110, 194-225`. |
| **SPL-R2** | `TokenCpiOwnerWriteRow` | **ADOPT** | `SystemSafeOwnerIx` narrows `allocateSeed` (`SPL2-F1`) and all owner-changing System instructions; clause (c) requires `(before target).copied_data.deref.val.length = 0` (`SPL2-F3`). | **True.** Matches Agave `solana-system-program-4.2.1/src/system_processor.rs:80-182, 488-529`. |
| **SPL-R3** | `SplTokenProgramPoolCpiRow` | **ADOPT** | Tag-18 clause (a) adds `SafeAuthorityOwner` preservation for every key; clauses (b) and (c) use strengthened `SplVaultShape` carrying `SafeAuthorityOwner`. | **True.** Matches legacy `Tokenkeg` `3d53b934...` `processor.rs:83-142, 227-341, 998-1018`. |
| **SPL-R4** | `NonPoolSplTokenCustodyRow` | **ADOPT** | `SplVaultShape` now carries `SafeAuthorityOwner pool token system (st sv.authority)`, excluding every third program `thirdProg ∉ {system, pool, token}` (`SPL2-F2`). | **True (with documented SHA-256 PDA non-collision scope `SPL3-S1`).** Matches Agave owner-write rules and legacy `Tokenkeg` authority validation. |
| **SPL-R5** | `RootPdaNonSignerRow` | **ADOPT** | Unchanged. | **True.** Matches Agave `Transaction::verify` (`ed25519_dalek`) and `Pubkey::try_find_program_address` over top-level committed roots. |

---

## 1. Independent Rerun of All Three `AuditSpl2Indep` Refutations

All three blocking and medium refutations from `proofs/end-to-end/audit/AuditSpl2Indep.lean` were re-executed independently in `proofs/end-to-end/audit/AuditSpl3Indep.lean` against the repaired rows at `ccdfdaeb252`:

1. **`SPL2-F1` (`AllocateWithSeed(..., 355, token)` against `SPL-R2` clause (b))**:
   - **Why it no longer applies**: `SystemSafeOwnerIx.allocateSeed` (`E2ESplRows.lean:725-727`) now requires `owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355)`. `AuditSpl3Indep.probe4_spl2F1_allocateSeed_guard_false` (`4` axioms) proves directly that this guard is false at `owner = token, space = 355#u64` whenever `system ≠ token` and `pool ≠ token`. `AuditSpl3Indep.probe4_spl2F1_allocate_with_seed_now_satisfies` (`13` axioms) reruns the exact Agave `AllocateWithSeed(key, base, seed, 355, token)` model from `AuditSpl2Indep.probe5_new1` and proves that it now satisfies repaired `TokenCpiOwnerWriteRow`.
   - **Right reason check**: The failure event `TheoremA3BadSpl` is unchanged; only the over-broad System-instruction class was narrowed to exclude `AllocateWithSeed` creating a 355-byte `Tokenkeg` account (which the pinned Pool never emits: `programs/aspis-pool/src/processor.rs:915` calls `allocate_with_seed` only with `owner = pool` and `space = 208`).

2. **`SPL2-F2` (Third-program authority hijack, Multisig creation, and vault drain against `SPL-R4`)**:
   - **Why it no longer applies**: `SplVaultShape` (`E2ESplRows.lean:213-218`) now replaces `NotTokenMultisig token (st sv.authority)` with `SafeAuthorityOwner pool token system (st sv.authority)`, requiring `(st sv.authority).copied_owner ∈ {system, pool, token}` in addition to `NotTokenMultisig`. `AuditSpl3Indep.probe4_spl2F2_third_program_authority_now_satisfies` (`10` axioms) reruns the exact `NoPool44` third-program resize-reassign-Multisig-drain root from `AuditSpl2Indep.probe5_new2`, proves `¬ SafeAuthorityOwner pool token system (root.pre sv.authority)` and `¬ SplVaultShape pool token system sv root.pre`, and proves that the root now satisfies repaired `NonPoolSplTokenCustodyRow`.
   - **Right reason check**: Neither `TheoremA3BadSpl` nor `UnearnedSplPayout` was weakened. Instead, the vault invariant was strengthened to exclude third-program ownership of `sv.authority`, and `E2ESplGenesisBridge` + `as8i_spl_third_program_attack_impossible` prove that this strengthened invariant holds from `AS8I` genesis through every subsequent committed transaction.

3. **`SPL2-F3` (Pre-filled 355-byte System account under `allocate(target, 165); assign(target, token)` against `SPL-R2` clause (c))**:
   - **Why it no longer applies**: `TokenCpiOwnerWriteRow` clause (c) (`E2ESplRows.lean:823-830`) now requires `(before target).copied_data.deref.val.length = 0`. `AuditSpl3Indep.probe4_spl2F3_prefilled_355_now_satisfies` (`13` axioms) reruns the exact total-function Agave model from `AuditSpl2Indep.probe5_new3` (where `allocate(target, 165)` is a no-op on a 355-byte System account while `assign(target, token)` sets `copied_owner := token`) and proves that it now satisfies repaired `TokenCpiOwnerWriteRow`.
   - **Right reason check**: On the Pool's pre-funded `AS8I` vault-creation path (`programs/aspis-pool/src/processor.rs:1127`), `plan_vault_initialization` explicitly checks `vault_account.data_is_empty()`. `E2ESplDispatchExhaustiveness.plan_vault_initialization_create_empty` extracts that check from `AspisX2`, and `spl_nonterminal_preserves` / `as8i_spl_establishes_vault_spec_and_shape` discharge `(before target).copied_data.deref.val.length = 0` using four already-adopted 11 and 13 December 2026 rows (`UnseededWritableRow`, `CopyOwnerAndAccountFrame`, `DataIsEmptyLink`, `TransferPreservesRow`).

---

## 2. Exact Text of `SPL-R2` (b) and (c) and Check Against Agave `4.2.1` `system_processor.rs`

### Exact Lean Text (`proofs/end-to-end/E2ESplRows.lean:719-739, 804-830`)

```lean
inductive SystemSafeOwnerIx (pool token system : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) : Prop where
  | transfer (payer account : solana_pubkey.Pubkey) (lamports : U64)
      (h : solana_system_interface.instruction.transfer payer account lamports = .ok ix)
  | allocate (account : solana_pubkey.Pubkey) (space : U64)
      (h : solana_system_interface.instruction.allocate account space = .ok ix)
  | allocateSeed (account base : solana_pubkey.Pubkey) (seed : Str) (space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355))
      (h : solana_system_interface.instruction.allocate_with_seed account base seed space owner = .ok ix)
  | create (payer account : solana_pubkey.Pubkey) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355))
      (h : solana_system_interface.instruction.create_account payer account lamports space owner = .ok ix)
  | assign (account owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool)
      (h : solana_system_interface.instruction.assign account owner = .ok ix)
  | createSeed (payer account base : solana_pubkey.Pubkey) (seed : Str) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355))
      (h : solana_system_interface.instruction.create_account_with_seed payer account base seed lamports space owner = .ok ix)
  | assignSeed (account base : solana_pubkey.Pubkey) (seed : Str) (owner : solana_pubkey.Pubkey)
      (hOk : owner = system ∨ owner = pool)
      (h : solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ix)

def TokenCpiOwnerWriteRow (pool token system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  system ≠ token → pool ≠ token →
  -- (a) Non-owner write exclusion on `token`-owned accounts for System CPIs:
  (∀ ix before key, (before key).copied_owner = token → ix.program_id = system →
    (∀ infos,
      (u ix infos before key).copied_owner = (before key).copied_owner ∧
      (u ix infos before key).copied_data = (before key).copied_data) ∧
    (∀ infos seeds,
      (s ix infos seeds before key).copied_owner = (before key).copied_owner ∧
      (s ix infos seeds before key).copied_data = (before key).copied_data)) ∧
  -- (b) Safe-owner System CPIs preserve `SafeAuthorityOwner` for every key:
  (∀ ix before key, ix.program_id = system → SystemSafeOwnerIx pool token system ix →
    SafeAuthorityOwner pool token system (before key) →
    (∀ infos, SafeAuthorityOwner pool token system (u ix infos before key)) ∧
    (∀ infos seeds, SafeAuthorityOwner pool token system (s ix infos seeds before key))) ∧
  -- (c) Two-step `allocate(target, space); assign(target, token)` with `space ≠ 355` and
  --     empty pre-allocate data `(before target).copied_data.deref.val.length = 0`
  --     preserves `SafeAuthorityOwner` for every key:
  (∀ target space ixAlloc ixAssign before key infos1 seeds1 infos2 seeds2,
    solana_system_interface.instruction.allocate target space = .ok ixAlloc →
    solana_system_interface.instruction.assign target token = .ok ixAssign →
    space.val ≠ 355 →
    (before target).copied_data.deref.val.length = 0 →
    SafeAuthorityOwner pool token system (before key) →
    SafeAuthorityOwner pool token system
      (s ixAssign infos2 seeds2 (s ixAlloc infos1 seeds1 before) key))
```

### Direct Verification Against Agave `4.2.1` (`solana-system-program-4.2.1/src/system_processor.rs`)

Checked line by line against `solana-system-program-4.2.1/src/system_processor.rs`:

1. **`allocate` (`:80-115`)**: checks `address.is_signer(signers)`, rejects `!account.get_data().is_empty() || !system_program::check_id(account.get_owner())` with `SystemError::AccountAlreadyInUse` (`:93-100`), rejects `space > MAX_PERMITTED_DATA_LENGTH`, and calls `account.set_data_length(space as usize)` (`:112`). It never changes `owner`, so any mutated account remains `system`-owned (`system ≠ token`), preserving `SafeAuthorityOwner`.
2. **`assign` (`:117-135`)**: returns early if `account.get_owner() == owner`, checks `address.is_signer(signers)`, and calls `account.set_owner(&owner.to_bytes())` (which in `solana-transaction-context-4.2.1/src/instruction_accounts.rs:91-111` requires `is_owned_by_current_program()` and `is_zeroed(data)`). Notice `assign` has **no** empty-data check, so on a non-empty zeroed System account `allocate` fails while `assign` succeeds. Under `SystemSafeOwnerIx.assign` and `assignSeed`, `owner` is restricted to `system ∨ pool`, both distinct from `token`, so `SafeAuthorityOwner` is preserved regardless of existing byte length.
3. **`allocate_and_assign` (`:137-147`)**: executes `allocate(...)?; assign(...)` sequentially with `?` early return. It is invoked by `CreateAccount` (`:150-182, 330-352`), `CreateAccountWithSeed` (`:354-378`), and `AllocateWithSeed` (`:498-519`). If `!to.get_data().is_empty()`, `allocate` fails and `assign` is never reached, so the account is unchanged. If `allocate` succeeds, the byte length becomes `space` and `assign` sets `owner`. Under `owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355)`, the post-state can never be a 355-byte `token`-owned account and can never have `owner ∉ {system, pool, token}`.
4. **`transfer` (`:216-243`)**: modifies lamports only, never `owner` or `data`.
5. **Clause (c) (`allocate(target, space); assign(target, token)` with `space.val ≠ 355` and `(before target).data.length = 0`)**:
   - For `key ≠ target`: `solana_system_interface::instruction::allocate(target, space)` and `assign(target, token)` name only `target` at instruction account index `0`, so `key` is untouched.
   - For `key = target`: if `(before target).copied_owner ≠ system`, both instructions fail (no-op). If `(before target).copied_owner = system`, `allocate` either succeeds (setting `data.length = space ≠ 355`) or fails as a no-op (leaving `data.length = 0 ≠ 355`), and `assign(target, token)` then either succeeds (setting `owner = token` with `data.length ∈ {0, space}`, never `355`) or fails as a no-op (leaving `owner = system`). All four outcomes satisfy `SafeAuthorityOwner pool token system`.

Both `SPL-R2` (b) and (c) are therefore faithful to Agave `4.2.1`.

---

## 3. Audit of `SPL-R4`, the `AS8I` Genesis Bridge, Ed25519 Lemmas, and New Counterexample Attempts

### 3.1 Is `as8i_spl_establishes_full_valid_and_shape` Genuinely Proved from Pinned `AS8I` Code?

**Yes, for every property that `AS8I` inspects on-chain, while explicitly retaining the three pre-genesis inputs on `sv.authority` that `AS8I` never receives as an `AccountInfo` (`SPL3-S2`).**

Direct inspection of `proofs/end-to-end/E2ESplGenesisBridge.lean`:

- `processTraceAt7S_init_of_as8i` (`:798-908`) and `as8i_spl_branch_extract` (`:707-796`) unfold `processTraceAt7S`, `dispatchTraceAt7S`, and `initializeTrace` from pinned `AspisX2`, rule out the 12-account native-SOL initialisation branch via `infos.val.length = 14`, and extract `plan_initialize_accounts_v1`, `create_initialize_accounts_v1`, `initialize_vault_account`, and `initializeWrites` directly.
- Both `VaultPreparationV1` branches are proved:
  - **`CreateAndInitialize`** (`:998-1061`): `initialize_vault_create_copy_and_check` extracts the final `.invoke_copy_v1` call (`InitializeAccount3`) and `require_initialized_empty_vault_copy_v1`; `AspisRefine.Pool.VaultConfig.checked_copy` proves `Initial11`, `Canonical11`, and `amount = 0`; the extended `.invoke_copy_v1` clause of `SPL-R1` bridges `copy` to `e.post vaultAcc.key`; `initializeWrites_excludes_key` + `rows.writeFrame` prove subsequent writes to indices `0..8` leave `accounts[10]` untouched; `plan_vault_initialization_create_empty` + `DataIsEmptyLink` + `fold_slotCreationExcludesKey_untouched` + `TransferPreservesRow` discharge `SPL-R2(c)`'s empty-data guard; and `fold_splSafeCallLog_preserves_safeAuthority` + `fold_splInitVaultCallLog_preserves_safeAuthority` + `fold_writesOnly_preserves_safeAuthority` prove `SafeAuthorityOwner` at `e.post authority`.
  - **`InitializedEmpty`** (`:1062-1106`): `existing_plan_checked` + `checked_existing_carried` prove `Initial11`, `Canonical11`, and `amount = 0` from `e.pre vaultAcc.key`; `existing_initialization_no_calls` proves `vcalls = []`; `fold_slotCreationExcludesKey_untouched` + `fold_writesOnly_untouched` prove `e.post vaultAcc.key = e.pre vaultAcc.key`; and the safe-call / write preservation lemmas prove `SafeAuthorityOwner` at `e.post authority`.
- **Remaining explicit pre-genesis inputs (`hGenesisSys`, `:1136-1141`)**: `(e.pre authority).copied_owner = system`, `authority ≠ system`, and `∀ inc, SOLANA_INCINERATOR_ID = .ok inc → authority ≠ inc`. Because `AS8I` takes 14 accounts and never passes `sv.authority` as an `AccountInfo`, `(e.pre authority).copied_owner = system` cannot be proved from `AS8I` alone and is rightly stated as a pre-genesis hypothesis.

### 3.2 Is `as8i_spl_third_program_attack_impossible` True for Every Subsequent Transaction Sequence, Including Pool CPI to Third Programs?

**Yes, within the proved `Transactions13` / `TxClassSharedE2ENoG3` / `SPL-R1..R5` model (`E2ESplVaultCustody.lean:1809-1927`).**

Tracing every possible subsequent transition in `rest`:

- **Failed transactions**: `failedTx_nonDebitingSpl` preserves `SplVaultShape` and `SafeAuthorityOwner` via adopted `FailedTransactionRow43`.
- **Committed transaction preprocessing**: `preprocess13_nonDebitingSpl` preserves `SplVaultShape` and `SafeAuthorityOwner` via adopted `preprocess13`.
- **Non-Pool roots (calling any third program `X ≠ pool`)**: `RootClassE2ENoG3` + adopted `NestedPoolGateS` establish `NoPool44 pool root`, and `SPL-R4` (`NonPoolSplTokenCustodyRow`) preserves `SplVaultShape` and `SafeAuthorityOwner`. Because `SafeAuthorityOwner` already holds at `root.pre`, `X ∉ {system, pool, token}` does not own `sv.authority` and cannot resize or reassign it (modulo `SPL3-S1`, the 256-bit SHA-256 cross-program PDA / `create_with_seed` non-collision scope).
- **Pool non-terminal roots (`AS8I`, `AS8C`, `AS8D`)**: `spl_nonterminal_preserves` proves from `AspisX2` that the Pool invokes only `system` (via `SystemSafeOwnerIx` or empty-data `allocate(165); assign(token)`) and `token` (tag 18 or unsigned tag 12), making zero CPIs to any third program.
- **Pool terminal roots (`ASQ8`), including Pool CPI to the verifier program (a third program)**: `spl_terminal_frames` (`E2ESplVaultCustody.lean:701-961`) decomposes `ASQ8` into `prepareTrace` (`SystemSafeOwnerIx`), `verifyTrace` (CPI to the verifier program), `settleTrace`/`feeTrace` (`transfer_lamports_v1` or signed `Tokenkeg` tag 12), and `terminalWrites`. Crucially, `verifier_foldS` (`E2EPortH1Chain.lean:530-552`, using `verifyTrace_readonlyS` proved from `AspisX2` plus adopted `rows.verifierFrame`) proves that every `AccountMeta` in the verifier CPI is read-only (`is_writable = false`), so the verifier CPI leaves the entire `PhysicalAccountState` — including `sv.authority` and `sv.vaultKey` — identically unchanged.

### 3.3 Do `system_program_y_zero_on_ed25519_curve` and `off_curve_y_ne_zero` Establish That the Vault Authority Has No Private Key?

**No (`SPL3-F1`).** Direct inspection and `AuditSpl3Indep.probe5_new5_ed25519_curve_equation_mismatch` show three separate limitations:

1. **Wrong algebraic equation for `y ≠ 0`**: The real Ed25519 twisted Edwards curve `-x^2 + y^2 ≡ 1 + (-121665/121666) x^2 y^2 (mod 2^255 - 19)` clears denominators to `(121666 * y^2 + 121665 * x^2 * y^2) % p = (121666 * x^2 + 121666) % p`. `E2ESplRows.IsOnEd25519CurveY` (`E2ESplRows.lean:167-172`) instead defines the condition as `(x * x + 1 + 121665 * x * x * y * y) % ed25519Prime = (y * y + 121666 * (0 : Nat)) % ed25519Prime ∨ (y = 0 ∧ (x * x + 1) % ed25519Prime = 0)`, omitting the `121666` factor and flipping the sign of the `121665` term. `AuditSpl3Indep.probe5_new5_ed25519_curve_equation_mismatch` proves in Lean (`1` axiom `propext`) that `IsOnEd25519CurveY 2` holds (with explicit witness `x_w2 = 0x5a91...c0fb`) even though `y = 2` is off the real Ed25519 curve, while real Ed25519 point `(x_r4 = 0x4617...a5bf, 4)` fails the `IsOnEd25519CurveY` equation.
2. **Disconnected from `Canonical11` and `sv.authority ≠ system`**: `IsOnEd25519CurveY` operates on a standalone `Nat`. Nothing in `E2ESpl*` connects `Canonical11 pool sv.authority` to `¬ IsOnEd25519CurveY y` or connects `sv.authority = system` to `y = 0`. Every `*_from_as8i_genesis` theorem takes `sv.authority ≠ system` explicitly in `hAs8i`, and programmatic closure inspection confirms `usesEd25519Lemma = false` for all six headline theorems.
3. **Does not address Ed25519 private keys**: Even if corrected, `system_program_y_zero_on_ed25519_curve` only establishes that `y = 0` (`[0u8; 32]`) lies on the curve, so an off-curve `y` is nonzero. The runtime fact that an off-curve PDA has no valid Ed25519 signature (and therefore cannot sign a top-level transaction or System instruction under `NoPool44`) is captured by `SPL-R4` and `SPL-R5`, justified directly by `solana-pubkey-2.4.0` (`try_find_program_address` / `!bytes_are_curve_point`) and `solana-transaction-4.1.5` (`Transaction::verify` / `ed25519_dalek`), not by `off_curve_y_ne_zero`.

Because `IsOnEd25519CurveY` does not enter any headline theorem or proposed row, `SPL3-F1` is non-blocking, though the broken `y ≠ 0` disjunct should be corrected or removed in a follow-up cleanup.

### 3.4 Five New Independent Counterexample Attempts Against `SPL-R2`, `SPL-R4`, and Token-2022

1. **New Attempt 1 — Reversed `assign(target, token); allocate(target, 165)` order on a 355-byte System account (`AuditSpl3Indep.probe5_new1_splR2_reversed_assign_before_allocate`, `13` axioms)**:
   - On Agave `4.2.1`, running `assign(target, token)` before `allocate(target, 165)` on a 355-byte System account succeeds on `assign` and fails on `allocate`, producing a 355-byte `token`-owned Multisig (`¬ SafeAuthorityOwner`). Proved that this Agave transition still satisfies repaired `TokenCpiOwnerWriteRow` because `assign(target, token)` is excluded from `SystemSafeOwnerIx` and clause (c) requires `allocate` first and `(before target).data.length = 0`. **Attack blocked.**
2. **New Attempt 2 — Closed and Agave-reaped `sv.authority` at the same address (`AuditSpl3Indep.probe5_new2_splR4_closed_reaped_token_authority_still_safe`, `10` axioms)**:
   - Starting from a 165-byte `token`-owned `sv.authority` (admitted by `SafeAuthorityOwner`!) with `amount = 0` and attacker-controlled owner, a `NoPool44` root calls `Tokenkeg::CloseAccount` (no signature needed from `sv.authority`), dropping lamports to `0`, and Agave reaps `sv.authority` to `{ owner := system, lamports := 0, data := [] }`. Proved that `SplVaultShape` and `SafeAuthorityOwner` remain satisfied at `root.post` and `sv.vaultKey` is untouched; once reaped to `system`, recreating `sv.authority` as a 355-byte Multisig still requires `sv.authority` to sign. **Attack blocked.**
3. **New Attempt 3 — Token-2022 authority and Token-2022 vault account (`AuditSpl3Indep.probe5_new3a_token2022_authority_excluded_by_splR4`, `10` axioms; `probe5_new3b_as8i_rejects_token2022_vault`, `16` axioms)**:
   - Proved that a `token2022 ∉ {system, pool, token}` owner on `sv.authority` violates `SafeAuthorityOwner` (hence cannot refute repaired `SPL-R4` and is prevented after `AS8I` by `as8i_spl_third_program_attack_impossible`), and proved directly from pinned `AspisX2` (`processor.plan_vault_initialization`) that a Token-2022-owned `vaultAcc` is rejected on both `CreateAndInitialize` and `InitializedEmpty`. **Attack blocked.**
4. **New Attempt 4 — Cross-program PDA / `create_with_seed` SHA-256 collision on a System-owned `sv.authority` (`AuditSpl3Indep.probe5_new4_splR4_cross_program_pda_collision_scope`, `10` axioms)**:
   - Exhibits the exact `NoPool44` root where a System-owned `sv.authority` is converted into a 355-byte `Tokenkeg` Multisig and drains `sv.vaultKey`, proving `¬ NonPoolSplTokenCustodyRow pool token system root`. On real Agave (`solana-pubkey-2.4.0/src/lib.rs:522-540`), this requires a 256-bit SHA-256 second-preimage collision against either a foreign program PDA (`X ≠ pool`) or `create_with_seed` (domain-separated from `PDA_MARKER`), pinning down scope item `SPL3-S1`.
5. **New Attempt 5 — Curve-equation check on `IsOnEd25519CurveY` (`AuditSpl3Indep.probe5_new5_ed25519_curve_equation_mismatch`, `1` axiom)**:
   - Identified and machine-checked non-blocking finding `SPL3-F1` above.

---

## 4. Audit of `theoremA5_SPL_from_as8i_genesis`, `theoremB6_SPL_*_from_as8i_genesis`, Bounds, Non-Vacuity, and Axioms

All programmatic type, closure, event, bound, non-vacuity, and axiom checks in `AuditSpl3Indep.lean` passed:

1. **Full statements and genesis premise discharge (`TYPE_CHECK` and `SAME_EVENT`)**:
   - `theoremA5_SPL_from_as8i_genesis` (`E2ESplTheoremA5.lean:924-1061`, `54` binders): `R1..R5 = (true, true, true, true, true)` directly in the type; `hypValid = false`, `hypShape = false`, `hypInit11 = false`, `hypCanon11 = false`, `hypAuthPda = true`; `8` conjuncts; `lhs4 == lhs5 == lhs8 = (true, true)` on `TheoremA3BadSpl`; conjunct 8 uses `exactSoundCost Q k + epsP2Coll Q_P_tot`; `hasAlloc = false`; `hasPreFee = false`; `usesEd25519Lemma = false`.
   - `theoremB6_SPL_unified_from_as8i_genesis` (`E2ESplTheoremB6.lean:880-1222`, `146` binders) and `theoremB6_SPL_inMemory_from_as8i_genesis` (`E2ESplTheoremB6.lean:1280-1359`, `136` binders): `R1..R5 = (true, true, true, true, true)` directly in the type; `hypValid = false`, `hypShape = false`, `hypInit11 = false`, `hypCanon11 = false`, `hypAuthPda = true`; `8` conjuncts; `lhs4 == lhs8 = true` on `unifiedBadSpl`; conjunct 8 uses `b6SharpBound`; `hasAlloc = true` (`HonestProverAllocSucceeds`, explicit non-adopted premise matching native SOL); `hasPreFee = false`; `usesEd25519Lemma = false`.
2. **Sharp bit-security bounds (`AuditSpl3Indep.probe3_a5_spl_bits`, `probe3_b6_spl_bits`, `3` Init axioms each)**:
   - `A5-SPL` at `Q = 2^64, k = 2^20, nPre = 2^19, nCamp = 2^19`: `104.14 < log2(Q / sharp) < 104.15` (`104.141939` bits).
   - `B6-SPL` at `releaseBudget`: `103.10 < log2(work / sharp) < 103.11` (`103.102108` bits).
3. **Non-vacuity witnesses (`NONVAC_HYP` and direct proof inspection)**:
   - `ValidSplWithdrawalExecutes` (`E2ESplNonVacuity.lean:254-368`) has `hasValid = false`, `hasShape = false`, `hasInit11 = false`, `hasCanon11 = false`, zero universal quantifiers, and zero completeness rows.
   - `nonvacuity_theoremA5_SPL_conditional` (`89` axioms) and `nonvacuity_theoremB6_SPL_conditional` (`114` axioms) genuinely instantiate `theoremA5_SPL_from_as8i_genesis` and `theoremB6_SPL_inMemory_from_as8i_genesis` on the seven-round genesis lifecycle (`AS8I`, `AS8D`, `AS8C`, proof upload, `ASQ8` SPL withdrawal, derived 208-byte occupied-marker double-spend rejection, and fresh-marker forgery rejection), proving `SplVaultSpecValid`, `SplVaultShape`, positive mass, positive SPL debit, and both rejections from the translated code.
   - `spl_rows_jointly_satisfiable_unconditional` and `spl_rows_jointly_satisfiable_concrete` (`17` axioms each) unconditionally satisfy all five repaired rows `SPL-R1..R5` simultaneously on a concrete `.call` root with non-empty `infos = [acc]` (`acc.is_signer = false`) and non-vacuous `.ok (.Ok ...)` return values for both `execute` and `execCopyOne`.
4. **Axiom counts and transitive closure audit**:
   - `theoremA5_SPL` and `theoremA5_SPL_from_as8i_genesis`: **`89`** axioms (`3` Init, `6` Shared, `27` X1, `53` X2, `0` Prover), `0` forbidden, `0` unexpected modules, `0` bad closure hits (`15,425` / `15,419` closure constants).
   - `theoremB6_SPL_unified` and `theoremB6_SPL_unified_from_as8i_genesis`: **`114`** axioms (`3` Init, `6` Shared, `27` X1, `53` X2, `25` Prover), `0` forbidden, `0` unexpected modules, `0` bad closure hits (`30,517` closure constants each).
   - `theoremB6_SPL_inMemory` and `theoremB6_SPL_inMemory_from_as8i_genesis`: **`114`** axioms (`3` Init, `6` Shared, `27` X1, `53` X2, `25` Prover), `0` forbidden, `0` unexpected modules, `0` bad closure hits (`30,542` closure constants each).
   - `as8i_spl_establishes_vault_spec_and_shape`, `as8i_spl_establishes_full_valid_and_shape`, `as8i_spl_third_program_attack_impossible`: **`62`** axioms each, `0` forbidden, `0` unexpected modules.

---

## 5. Clean Recompilation Receipts from Empty Object Directory

All nine `E2ESpl*` modules at `ccdfdaeb252` plus `AuditSpl3Indep` were recompiled from a verified empty object directory (`OBJ_PRE_COUNT = 0`) against the read-only pinned `0cc6729ce69` and `1b85fbcc301` objects (`STAGED.sha256 = 9d56fa68d2f56301983580e75b5639bd1dbc19c8b9e63ae92fc9998842e234ff`), one file at a time, on the dedicated Linux build host inside a cgroup scope capped at `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`, using pinned Lean `4.36.0-rc2` (binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`) with `-j1 -M7000 -DElab.async=false`.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Warns | Source SHA-256 | `.olean` SHA-256 |
|---|---:|---:|---:|---:|---:|---|---|
| `E2ESplRows` | 0 | 5.04 | 5,755,588 | 0 | 0 | `e2a7f6252b42545f09dacc304f3e6277489bfe45c74b7b959396c5c83258afbc` | `2dc8c7346b24d60115315629da8508a0bdf125be0cfc312c6b6a0bd08f952c96` |
| `E2ESplDispatchExhaustiveness` | 0 | 36.09 | 6,350,568 | 0 | 0 | `b24979dbaca82e30f80771036bff01705ddcabd2d64ad003c8295d647a7df546` | `2c608b8e1eb8ea21e3f807b59de33483f7ad75007bafa3ff9a2d1866fedb266d` |
| `E2ESplGenesisBridge` | 0 | 16.63 | 5,916,896 | 0 | 0 | `37bb47eb7894ed6445a30055a893c7afa46ba2cbabbfbb975b37c3c2a0bff65e` | `48ab50ec57f52898e5ff34630e614f95cbe9f6e14d77b6c6dfd9361b52595707` |
| `E2ESplVaultCustody` | 0 | 17.67 | 5,958,716 | 0 | 0 | `8d592dc11960423aaffd77d621dc9be26dcce17d5b909791f0d868cf7fbcca6b` | `a0b5da3b240e1e17251b9e5977e80cf91879c1cb4234cf6456d667933183d4ee` |
| `E2ESplTheoremA5` | 0 | 6.20 | 5,757,192 | 0 | 0 | `29cf176c4cdcfb57896908299e2a9039c13cd292430d83baa9a412bfa6c32a1c` | `f5abfc1b243367528ac260dd2c7f8befc0720a0ba4edc390a6e9a6df02073a2e` |
| `E2ESplTheoremB6` | 0 | 16.26 | 7,003,560 | 0 | 0 | `e918cd02cc6294903f59e249dba357a9f446e75fee21d2b7fcf6632fe977a643` | `086d5aa5f93b420acbf1310e801ebe8df729a12bb094fb243bb7e728351b5ecd` |
| `E2ESplNonVacuity` | 0 | 10.85 | 7,080,312 | 0 | 0 | `71d0fbbe02eb226dc131377cb468da10afadcb09ae5fe65be81e6afa83523c62` | `355fb10ac550922b0c2187d90fa2c38228c6b7ebcc0a82889e12151aec38bfce` |
| `E2ESplB6NonVacuity` | 0 | 10.35 | 7,068,344 | 0 | 0 | `c8c9752be82af1e33852acf53fd978b89d7ed2b18f62bd160199f78742d8ad69` | `787387e303e08a4d21357999ffba482ddb81d1415849684f369318631f7ae387` |
| `E2ESplRepairProbes` | 0 | 8.96 | 7,046,928 | 0 | 0 | `6bd9d482ac6c71f43f04f558205d877a6512f16bfdbb9b5231580e4f82eabd8e` | `9951333dd0ac7d2239ba100261e0e581f083bc4e966a67ee6d2ce55ee53033d7` |
| `AuditSpl3Indep` | 0 | 10.38 | 7,015,744 | 0 | 0 | `fe78e259eeb58bbd2c69cc0f0c5990a2ee63d50cfbc138adf0d2c7b495d826f7` | `f2cdab65ba301d361c5c788414e98e3f97c0e4d53da4a3e988838ec682709ddc` |

Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, and zero forbidden axioms appear in any of the audited modules or headline theorems.

---

## 6. Row-by-Row Adoption Recommendations and Plain-English Descriptions for the Owner

### `SPL-R1` (`SignedCopyTwoCpiReadbackRow32`) — **ADOPT**

When the Aspis pool invokes the Solana runtime for a cross-program call to the SPL Token program, the pool reads the updated account buffers straight back from the runtime after the call succeeds, reading both the vault account and the destination account during a withdrawal or fee payment (`invoke_signed_copy_two_v1`) and reading the newly initialised vault account during pool setup (`invoke_copy_v1`). This assumption states that those returned account copies match the real post-call owner, lamports, and data bytes held by the Solana runtime at the indexed account addresses. It extends the already-adopted single-account readback assumptions used for native SOL pools to the two copy wrappers used by legacy SPL token pools, and it matches Agave `4.2.1` and `programs/aspis-pool/src/account_write.rs`.

### `SPL-R2` (`TokenCpiOwnerWriteRow`) — **ADOPT**

When the Aspis pool creates markers, checkpoints, or vault accounts, the pool invokes the Solana System program, which performs zero nested cross-program calls and writes only to System-owned accounts. This assumption states three consequences of that System-program behaviour when the System program, the Aspis pool, and the legacy SPL Token program have distinct addresses. First, a System call leaves the owner and bytes of every existing SPL Token account unchanged. Second, every single-step System instruction that restricts its target owner to the System program, the Aspis pool, or the SPL Token program with a byte length other than 355 preserves the vault authority's safe-owner invariant (`copied_owner` in `{system, pool, token}` and never a 355-byte token multisig). Third, the two-step sequence that allocates a non-355 byte length on an empty account and then assigns that account to the SPL Token program also preserves the safe-owner invariant, because even if the allocation fails on real Agave the account still has zero bytes and cannot become a 355-byte multisig when assigned.

### `SPL-R3` (`SplTokenProgramPoolCpiRow`) — **ADOPT**

Across all four active pool instructions, the Aspis pool calls the legacy SPL Token program with only two instruction codes, namely `InitializeAccount3` (tag 18) during pool setup and `TransferChecked` (tag 12) during deposits and withdrawals. This assumption records the behaviour of those two SPL Token instructions on an initialised, non-native token account that has no delegate and no close authority. Calling `InitializeAccount3` rejects any vault that is already live and never changes any account's owner or byte length, so the safe-owner invariant holds for every account. Calling an unsigned `TransferChecked` preserves the vault invariant and cannot decrease the vault balance when the vault authority satisfies the safe-owner invariant and carries `is_signer = false` in the account list, because legacy SPL Token then requires a direct signature from the vault authority. Calling a signed `TransferChecked` preserves the vault invariant and cannot decrease the vault balance unless the vault is named as the source account at index zero.

### `SPL-R4` (`NonPoolSplTokenCustodyRow`) — **ADOPT**

Any committed Solana instruction whose call tree never enters the Aspis pool must preserve the vault invariant, including the vault authority's safe-owner invariant, and must never reduce the vault's token balance for any valid legacy SPL token vault whose authority is a canonical off-curve pool PDA distinct from the System program and the Solana incinerator. Because the safe-owner invariant restricts the vault authority's owner to the System program, the Aspis pool, or the legacy SPL Token program with byte length not equal to 355, no third program owns the vault authority and no non-pool call can resize or reassign the vault authority to create a 355-byte token multisig, while legacy SPL Token rejects every unauthorised debit, burn, close, delegate, or authority change. Adopting this assumption includes the standard 256-bit SHA-256 non-collision scope that prevents another program's PDA or a `create_with_seed` address from colliding with the pool's vault authority address.

### `SPL-R5` (`RootPdaNonSignerRow`) — **ADOPT**

Every legacy SPL token vault in Aspis is controlled by a canonical program-derived address computed off the Ed25519 curve, which has no corresponding Ed25519 private key. This assumption states that in any committed top-level Solana transaction instruction, no account entry whose key equals a valid vault authority carries the transaction signer flag set to true. Because the Solana validator verifies an Ed25519 signature for every top-level signer and rejects public keys that do not decompress onto the curve, this property holds unconditionally on real Solana, while still permitting the Aspis pool to supply PDA signer privileges inside nested `invoke_signed` calls during authorised withdrawals.
