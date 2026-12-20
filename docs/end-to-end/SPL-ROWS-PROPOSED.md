# Adopted SPL Token Runtime Rows for End-to-End Soundness

**Status: ADOPTED (owner, 20 December 2026),** following independent re-audit `AUDIT-SPL-3` (`PASS-WITH-SCOPE`, `docs/end-to-end/AUDIT-SPL-3.md`). The filename `SPL-ROWS-PROPOSED.md` is retained so links in the historical audit reports (`AUDIT-SPL.md`, `AUDIT-SPL-2.md`, `AUDIT-SPL-3.md`) stay valid. Every legacy SPL Token end-to-end theorem in `proofs/end-to-end/E2ESpl*.lean` takes these five adopted rows as explicit hypotheses, with three explicit scope boundaries: legacy `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA` only (`SPL3-S3`), 256-bit SHA-256 cross-program PDA / `create_with_seed` non-collision on `SPL-R4` (`SPL3-S1`), and four pre-genesis deployment premises on the `*_from_as8i_genesis` theorems (`SPL3-S2`).

## Legacy SPL Token scope and why five additional rows are needed

The Pool program and the SPL soundness theorems cover the legacy SPL Token program (`TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`) only. The Rust program validates that every mint account has length 82, every token account has length 165, and every token account and mint is owned by `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, so Token-2022 accounts and Token-2022 extensions (transfer fees, permanent delegates, transfer hooks, and confidential transfers) fail closed in Rust and lie outside the scope of these rows and theorems.

For native SOL pools, the Pool program owns the vault account directly and debits lamports through `account_write::transfer_lamports_v1`, so the adopted native-SOL runtime rows cover only Pool-owned accounts, System program cross-program invocations (CPIs), and single-account signed CPI readback for marker creation and pool initialisation. A legacy SPL Token pool holds funds inside a 165-byte token account owned by `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, controlled by a canonical off-curve Pool program-derived address (PDA). Deposits and settlements cross the SPL Token CPI boundary, pool initialisation invokes `account_write::invoke_copy_v1` for `InitializeAccount3`, withdrawals read back both the vault account and the destination account through `account_write::invoke_signed_copy_two_v1`, and the runtime excludes off-curve PDAs from top-level transaction signers. The five rows below state those exact boundaries after incorporating the narrowing repairs from `docs/end-to-end/AUDIT-SPL.md` (`SPL-F1` and `SPL-F2`) and `docs/end-to-end/AUDIT-SPL-2.md` (`SPL2-F1`, `SPL2-F2`, `SPL2-F3`, `SPL2-F4`, and `SPL2-N1`).

| Row ID | Lean symbol | Boundary | Analogous adopted row |
| --- | --- | --- | --- |
| SPL-R1 | `AspisE2E.Spl.SignedCopyTwoCpiReadbackRow32` | Agave post-CPI readback for `invoke_signed_copy_two_v1` and `invoke_copy_v1` | `SignedCopyCpiReadbackRow32` (13 Dec 2026), `SignedCopyOwnerAndAccountReadbackRow32` (19 Dec 2026) |
| SPL-R2 | `AspisE2E.Spl.TokenCpiOwnerWriteRow` | Agave `4.2.1` System program (`ix.program_id = system`, `system ≠ token`, `pool ≠ token`) non-owner write exclusion and `SafeAuthorityOwner` preservation on Pool CPIs, with `allocate_with_seed` narrowed to `owner ∈ {system, pool}` or `(owner = token ∧ space ≠ 355)` and clause (c) guarded by empty pre-allocate data | `PoolCpiOwnerWriteRow` (8 Dec 2026) |
| SPL-R3 | `AspisE2E.Spl.SplTokenProgramPoolCpiRow` | Legacy `Tokenkeg` semantics for tags 18 (`InitializeAccount3`) and 12 (`TransferChecked`) on Pool CPIs, preserving `SafeAuthorityOwner` and narrowed on clause (b) by `SafeAuthorityOwner` and non-signer `sv.authority` | `SPL-LEGACY-EXEC21` contracts on `1b85fbcc301` |
| SPL-R4 | `AspisE2E.Spl.NonPoolSplTokenCustodyRow` | Combined Agave owner-write and legacy `Tokenkeg` authority-signer custody on committed non-Pool roots (`NoPool44`), narrowed to vaults whose authority satisfies `SafeAuthorityOwner` (`copied_owner ∈ {system, pool, token}` and not a 355-byte `Tokenkeg` Multisig) and is distinct from `system` and `incinerator` | `NonPoolVaultCustodyRow` and `nonPool_accounting16` on `1b85fbcc301` |
| SPL-R5 | `AspisE2E.Spl.RootPdaNonSignerRow` | Agave top-level transaction signature provenance excluding canonical off-curve Pool PDAs from root `is_signer = true` flags | Standard Ed25519 signature verification in Agave |

Native SOL's `PreprocessFeePayerOwnerRow` is absent from the SPL theorems because `preprocess13` already preserves `copied_owner` and `copied_data` for every account whose owner differs from the System program, which `preprocess13_nonDebitingSpl` proves directly. Four already-adopted runtime rows from 11 and 13 December 2026 (`UnseededWritableRow`, `CopyOwnerAndAccountFrame`, `DataIsEmptyLink`, and `TransferPreservesRow`) discharge the empty-data precondition of `SPL-R2` clause (c) on the `AS8I` pool-initialisation path without introducing any new proposed row or custom axiom.

## Shared vault predicates referenced by the rows

`proofs/end-to-end/E2ESplRows.lean` defines the following vault predicates carried by `SPL-R2` through `SPL-R5` and by `theoremA5_SPL`, `theoremA5_SPL_from_as8i_genesis`, `theoremB6_SPL_unified`, `theoremB6_SPL_unified_from_as8i_genesis`, `theoremB6_SPL_inMemory`, and `theoremB6_SPL_inMemory_from_as8i_genesis`.

```lean
def SOLANA_INCINERATOR_ID : Result solana_pubkey.Pubkey :=
  solana_pubkey.Pubkey.from_str_const (toStr "1nc1nerator11111111111111111111111111111111")

def NotTokenMultisig (token : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) : Prop :=
  ¬ (a.copied_owner = token ∧ a.copied_data.deref.val.length = 355)

def SafeAuthorityOwner (pool token system : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) : Prop :=
  (a.copied_owner = system ∨ a.copied_owner = pool ∨ a.copied_owner = token) ∧
  NotTokenMultisig token a

def SplVaultSpecValid (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec) : Prop :=
  Initial11 token sv.mint sv.authority sv.initial ∧
  Canonical11 pool sv.authority ∧
  sv.authority ≠ system ∧
  (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)

def SplVaultShape (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (st : PhysicalAccountState) : Prop :=
  (st sv.vaultKey).copied_owner = token ∧
  custodyConfigurationBytes (st sv.vaultKey) = custodyConfigurationBytes sv.initial ∧
  Live11 (st sv.vaultKey) ∧
  SafeAuthorityOwner pool token system (st sv.authority)

def NonDebitingSplTransition (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (b a : PhysicalAccountState) : Prop :=
  SplVaultShape pool token system sv b →
    SplVaultShape pool token system sv a ∧
    splVaultAmount (b sv.vaultKey) ≤ splVaultAmount (a sv.vaultKey)
```

Adding `SafeAuthorityOwner pool token system` inside `SplVaultShape` closes the third-program authority attack reported in `AUDIT-SPL-2.md` (`SPL2-F2`). For any real Aspis SPL pool initialised through pinned `AS8I`, `E2ESplGenesisBridge.lean` (`as8i_spl_establishes_full_valid_and_shape`) and `E2ESplVaultCustody.lean` (`as8i_spl_third_program_attack_impossible`) prove that `SplVaultSpecValid` and `SplVaultShape` hold at genesis and across all subsequent committed transactions, so no third program outside `{system, pool, token}` can ever own `sv.authority`.

---

## SPL-R1: `SignedCopyTwoCpiReadbackRow32`

**Location:** `proofs/end-to-end/E2ESplRows.lean` (`SignedCopyTwoCpiReadbackRow32For` and `SignedCopyTwoCpiReadbackRow32`).

### Plain-English explanation

When the Pool program settles an SPL withdrawal or a relayer fee, the Pool calls `account_write::invoke_signed_copy_two_v1`, which passes a signed CPI to Agave and immediately reads the updated owner, lamports, and data bytes of the vault account and the destination account back out of the caller's `AccountInfo` slice. When `AS8I` initialises a newly allocated SPL vault via `InitializeAccount3`, the Pool calls `account_write::invoke_copy_v1`, which passes an unsigned CPI to Agave and reads back the updated vault account copy. SPL-R1 states that whenever either wrapper succeeds along a committed Pool root's execution log, the copied account snapshots returned to the Pool match the physical post-CPI account states produced by Agave at those indexed account addresses. This row is the SPL counterpart of the adopted single-account readback rows `SignedCopyCpiReadbackRow32` and `SignedCopyOwnerAndAccountReadbackRow32`, and it says nothing about token transfer rules or the Pool's own withdrawal delta check, which Lean proves from the translated Rust program.

### Exact Lean definition

```lean
def SignedCopyTwoCpiReadbackRow32For {R : Type}
    (execute : SignedCopyTwoSemantics)
    (execCopyOne : solana_instruction.Instruction → Slice solana_account_info.AccountInfo → Usize →
      Result (core.result.Result account_write.AccountCopyV1 solana_program_error.ProgramError))
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop
  | _, [] => True
  | st, e :: rest =>
      (match e with
       | .pool (.invoke_signed_copy_two_v1 _ _ ix infos seeds first second (.Ok (copy1, copy2))) =>
           execute ix infos seeds first second = .ok (.Ok (copy1, copy2)) →
           (∀ a1, Slice.index_usize infos first = .ok a1 →
             s ix infos seeds st a1.key = copy1) ∧
           (∀ a2, Slice.index_usize infos second = .ok a2 →
             s ix infos seeds st a2.key = copy2)
       | .pool (.invoke_copy_v1 _ _ ix infos index (.Ok copy)) =>
           execCopyOne ix infos index = .ok (.Ok copy) →
           ∀ a, Slice.index_usize infos index = .ok a →
             u ix infos st a.key = copy
       | _ => True) ∧
      SignedCopyTwoCpiReadbackRow32For execute execCopyOne u s v w lp (effect32 u s v w lp st e) rest

def SignedCopyTwoCpiReadbackRow32 {R : Type}
    (execute : SignedCopyTwoSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop :=
  SignedCopyTwoCpiReadbackRow32For execute account_write.invoke_copy_v1 u s v w lp
```

### Source citations and witnesses

- **Agave runtime (`solana-program-runtime-4.2.1/src/cpi.rs`, `cpi_common` and `update_caller_account`):** after a CPI returns `Ok(())`, Agave copies the updated owner, lamports, and data of every writable non-executable account back into the caller's `AccountInfo` slice before returning control to the caller.
- **Aspis Pool wrappers (`programs/aspis-pool/src/account_write.rs:92-110` for `invoke_copy_v1` and `:194-225` for `invoke_signed_copy_two_v1`):** call `solana_program::program::invoke` or `invoke_signed`, borrow the indexed `account_infos` entries upon `Ok(())`, and return the copied `AccountCopyV1` values.
- **Witnesses:** `signedCopyTwoCpiReadbackRow32_sat` and `signedCopyTwoCpiReadbackRow32_refutable` (`proofs/end-to-end/E2ESplRows.lean`).

---

## SPL-R2: `TokenCpiOwnerWriteRow` (Narrowed to Agave `4.2.1` System Program CPIs)

**Location:** `proofs/end-to-end/E2ESplRows.lean` (`SystemSafeOwnerIx` and `TokenCpiOwnerWriteRow`).

### Plain-English explanation

When the Pool program calls the native Solana System program to transfer lamports, allocate space, assign ownership, or create a program-derived account, Agave `4.2.1` runs the built-in System processor, which performs zero nested CPIs and modifies only System-owned accounts. SPL-R2 states three consequences of that System-program behaviour under `system ≠ token` and `pool ≠ token`. First, clause (a) states that a System CPI leaves the owner and data bytes of every existing `Tokenkeg`-owned account unchanged. Second, clause (b) states that every `SystemSafeOwnerIx` instruction preserves `SafeAuthorityOwner` (`copied_owner ∈ {system, pool, token}` and not a 355-byte `Tokenkeg` Multisig) for every key. Reflecting Agave `4.2.1` `system_processor.rs:498-519` and `:137-147` (`allocate_and_assign`), `allocate_with_seed`, `create_account`, and `create_account_with_seed` are restricted to `owner = system ∨ owner = pool ∨ (owner = token ∧ space.val ≠ 355)`, while `assign` and `assign_with_seed` are restricted to `owner = system ∨ owner = pool`, closing `SPL2-F1` and excluding every third program outside `{system, pool, token}`. Third, clause (c) states that the two-step sequence `allocate(target, space); assign(target, token)` with `space.val ≠ 355` and empty pre-allocate data `(before target).copied_data.deref.val.length = 0` preserves `SafeAuthorityOwner` for every key, closing `SPL2-F3`: whether `allocate` succeeds (setting length to `space ≠ 355`) or fails as a no-op (leaving length `0 ≠ 355`), `assign(target, token)` produces at most a `token`-owned account whose byte length lies in `{0, space}` and can never equal `355`, while leaving every other key untouched. On the Pool's `AS8I` pre-funded branch, Lean discharges the empty-data precondition directly from `plan_vault_initialization`'s `data_is_empty()` check and the four adopted 11 and 13 December runtime rows.

### Exact Lean definition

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
  (∀ ix before key, (before key).copied_owner = token → ix.program_id = system →
    (∀ infos,
      (u ix infos before key).copied_owner = (before key).copied_owner ∧
      (u ix infos before key).copied_data = (before key).copied_data) ∧
    (∀ infos seeds,
      (s ix infos seeds before key).copied_owner = (before key).copied_owner ∧
      (s ix infos seeds before key).copied_data = (before key).copied_data)) ∧
  (∀ ix before key, ix.program_id = system → SystemSafeOwnerIx pool token system ix →
    SafeAuthorityOwner pool token system (before key) →
    (∀ infos, SafeAuthorityOwner pool token system (u ix infos before key)) ∧
    (∀ infos seeds, SafeAuthorityOwner pool token system (s ix infos seeds before key))) ∧
  (∀ target space ixAlloc ixAssign before key infos1 seeds1 infos2 seeds2,
    solana_system_interface.instruction.allocate target space = .ok ixAlloc →
    solana_system_interface.instruction.assign target token = .ok ixAssign →
    space.val ≠ 355 →
    (before target).copied_data.deref.val.length = 0 →
    SafeAuthorityOwner pool token system (before key) →
    SafeAuthorityOwner pool token system
      (s ixAssign infos2 seeds2 (s ixAlloc infos1 seeds1 before) key))
```

### Source citations and witnesses

- **Agave `4.2.1` runtime (`solana-system-program-4.2.1/src/system_processor.rs:93,117-147,498-519` and `solana-transaction-context-4.2.1/src/instruction_accounts.rs`):** the native System program performs zero CPIs, modifies only System-owned accounts, checks `!account.get_data().is_empty()` in `allocate` (lines 93 and 117–135), sets both data length and owner inside `allocate_and_assign` (lines 137–147, invoked by `CreateAccount`, `CreateAccountWithSeed`, and `AllocateWithSeed` at lines 498–519), and changes owner without checking data length in `assign` and `assign_with_seed`.
- **Witnesses and counterexample closure:** `tokenCpiOwnerWriteRow_sat` and `tokenCpiOwnerWriteRow_refutable` (`proofs/end-to-end/E2ESplRows.lean`); `probe4a_splR2_proxy_now_satisfies`, `probe5_spl2F1_allocate_with_seed_now_satisfies`, and `probe5_spl2F3_prefilled_355_now_satisfies` (`proofs/end-to-end/E2ESplRepairProbes.lean`) prove that the foreign proxy-CPI counterexample from `AUDIT-SPL.md` and both SPL-R2 refutations from `AuditSpl2Indep.lean` now satisfy repaired `TokenCpiOwnerWriteRow`.

---

## SPL-R3: `SplTokenProgramPoolCpiRow` (Narrowed Clause (b) and `SafeAuthorityOwner`)

**Location:** `proofs/end-to-end/E2ESplRows.lean` (`SplTokenProgramPoolCpiRow`).

### Plain-English explanation

Across its four active instructions, the Pool program calls legacy `Tokenkeg` using only two instruction tags: tag 18 (`InitializeAccount3`) during pool initialisation and tag 12 (`TransferChecked`) during deposits and terminal settlements. SPL-R3 states the effect of those two opcodes on any already-live clean non-native vault whose authority satisfies `SplVaultSpecValid` and `SafeAuthorityOwner`. Clause (a) states that tag 18 leaves every already-live vault's owner and data unchanged and preserves `SafeAuthorityOwner` for every key, because `_process_initialize_account` rejects any already-initialised or frozen account with `AlreadyInUse`, never changes any account's owner, and never reallocates any account to 355 bytes. Clause (b) states that an unsigned tag-12 `TransferChecked` via `invoke` preserves `SplVaultShape` (including `SafeAuthorityOwner` on `sv.authority`) and never decreases the vault's token balance whenever `sv.authority` carries `is_signer = false` throughout `infos`, because `validate_owner` then takes the single-signer branch and rejects any debit of a clean delegateless vault without a signature from `sv.authority`. Clause (c) states that a signed tag-12 `TransferChecked` via `invoke_signed` preserves `SplVaultShape` and never decreases the vault's token balance unless the vault is the transfer source at account index 0.

### Exact Lean definition

```lean
def SplTokenProgramPoolCpiRow (pool token system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  ((∀ sv, SplVaultSpecValid pool token system sv →
      ∀ ix infos st, ix.program_id = token → ix.data.slice.val.head? = some 18#u8 →
        SplVaultShape pool token system sv st →
        ((u ix infos st sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
         (u ix infos st sv.vaultKey).copied_data = (st sv.vaultKey).copied_data) ∧
        ∀ seeds,
          (s ix infos seeds st sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
          (s ix infos seeds st sv.vaultKey).copied_data = (st sv.vaultKey).copied_data) ∧
   (∀ ix infos st k, ix.program_id = token → ix.data.slice.val.head? = some 18#u8 →
      SafeAuthorityOwner pool token system (st k) →
      SafeAuthorityOwner pool token system (u ix infos st k) ∧
      ∀ seeds, SafeAuthorityOwner pool token system (s ix infos seeds st k))) ∧
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos st, ix.program_id = token → ix.data.slice.val.head? = some 12#u8 →
      (∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false) →
      SplVaultShape pool token system sv st →
      SplVaultShape pool token system sv (u ix infos st) ∧
      splVaultAmount (st sv.vaultKey) ≤ splVaultAmount (u ix infos st sv.vaultKey)) ∧
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos seeds st, ix.program_id = token → ix.data.slice.val.head? = some 12#u8 →
      SplVaultShape pool token system sv st →
      SplVaultShape pool token system sv (s ix infos seeds st) ∧
      (metaKey1 ix 0 ≠ some sv.vaultKey →
        splVaultAmount (st sv.vaultKey) ≤ splVaultAmount (s ix infos seeds st sv.vaultKey)))
```

### Source citations and witnesses

All references are to the pinned legacy SPL Token program repository `solana-program/token`, commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, `program/src/processor.rs` (1,347 lines, SHA-256 `400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`):

- **Clause (a), `InitializeAccount3` (tag 18):** `_process_initialize_account` (lines 83–142) unpacks the target account, checks `account.is_initialized()` at lines 105–107 (returning `TokenError::AlreadyInUse` for both `Initialized` and `Frozen` accounts), requires `data_len() == 165`, and never reassigns or resizes any account.
- **Clause (b), unsigned `TransferChecked` (tag 12 via `invoke`):** `process_transfer` (lines 227–341) updates only the 8-byte `amount` field at bytes `[64..72]` on non-native accounts and invokes `validate_owner` (lines 998–1018). When `sv.authority` satisfies `SafeAuthorityOwner` (hence `NotTokenMultisig`) and carries `is_signer = false` in `infos`, `validate_owner` bypasses the Multisig branch and rejects any debit of a clean delegateless vault.
- **Clause (c), signed `TransferChecked` (tag 12 via `invoke_signed`):** `process_transfer` (lines 227–341) debits only `source_account_info` at account index 0 and preserves `SplVaultShape` across non-native accounts.
- **Witnesses and counterexample closure:** `splTokenProgramPoolCpiRow_sat` and `splTokenProgramPoolCpiRow_refutable` (`proofs/end-to-end/E2ESplRows.lean`); `probe4c_splR3b_multisig_or_signer_now_satisfies` (`proofs/end-to-end/E2ESplRepairProbes.lean`) proves that an unsigned tag-12 debit under a 355-byte Multisig authority or an inherited signer in `infos` now satisfies narrowed `SplTokenProgramPoolCpiRow`.

---

## SPL-R4: `NonPoolSplTokenCustodyRow` (Narrowed to `SafeAuthorityOwner` Vaults)

**Location:** `proofs/end-to-end/E2ESplRows.lean` (`NonPoolSplTokenCustodyRow`).

### Plain-English explanation

A transaction can contain root instructions that never invoke the Pool program anywhere in their call tree (`NoPool44 pool root`, derived from the adopted `NestedPoolGateS` row). SPL-R4 states that any committed non-Pool root preserves `SplVaultShape pool token system sv` (including `SafeAuthorityOwner` on `sv.authority`) and never decreases `splVaultAmount` for every valid legacy SPL vault whose authority is a canonical off-curve Pool PDA distinct from `system` and `incinerator` and currently owned by `system`, `pool`, or `token` (with non-355 length when owned by `token`). Under `SafeAuthorityOwner`, every third program `thirdProg ∉ {system, pool, token}` is excluded from owning `sv.authority`, closing the third-program resize-and-reassign attack of `SPL2-F2`: if `sv.authority` is owned by `system`, System `allocate`, `assign`, and `create_account` all require `sv.authority` to sign (impossible for an off-curve Pool PDA under `NoPool44`, up to standard SHA-256 non-collision against cross-program PDAs and `create_with_seed` addresses); if owned by `pool`, Agave's owner-write rule forbids modifying `sv.authority` when `pool` is never invoked; if owned by `token` with `data_len ≠ 355`, legacy `Tokenkeg` never reallocates or reassigns accounts, so `sv.authority` can never become a 355-byte Multisig. Consequently, `validate_owner` takes the single-signer branch and rejects every unauthorised transfer, burn, close, delegate, or authority change, while `process_burn` and `process_close_account` cannot bypass `validate_owner` through the `system` or `incinerator` exemptions. Minting and inbound transfers can only increase the vault's token balance, and `FreezeAccount` and `ThawAccount` toggle only state byte 108 between `1` (`Initialized`) and `2` (`Frozen`), which `SplVaultShape` allows via `Live11`. For real Aspis SPL pools initialised through `AS8I`, `as8i_spl_third_program_attack_impossible` proves that `SafeAuthorityOwner` holds at genesis and after every committed transaction, so the third-program attack is provably impossible rather than excluded by assumption.

### Exact Lean definition

```lean
def NonPoolSplTokenCustodyRow (pool token system : solana_pubkey.Pubkey)
    (root : Execution21) : Prop :=
  NoPool44 pool root →
    ∀ sv, SplVaultSpecValid pool token system sv →
      NonDebitingSplTransition pool token system sv root.pre root.post
```

### Source citations, linkage to `1b85fbcc301`, and witnesses

- **Agave `4.2.1` runtime (`solana-transaction-context-4.2.1/src/instruction_accounts.rs:91-111,197-207`, `solana-system-program-4.2.1/src/system_processor.rs`):** only an account's owning program can modify its data or reassign its owner, and System instructions mutating a System-owned account require its signature; under `NoPool44` and `SafeAuthorityOwner`, no instruction in the non-Pool call tree can sign for `sv.authority` (up to SHA-256 non-collision between `pool`'s PDA derivation and any other program's PDA or `create_with_seed` derivation) or invoke `pool`, so `sv.authority` remains in `SafeAuthorityOwner`.
- **Legacy SPL Token program (`solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`, `program/src/processor.rs`):** `process_transfer` (227–341), `process_approve` (344–391), `process_set_authority` (423–517), `process_burn` (586–667, system/incinerator check at line 620), and `process_close_account` (671–709, system/incinerator check at line 689) all require `validate_owner` (998–1018) once `sv.authority` satisfies `SafeAuthorityOwner` and is distinct from `system` and `incinerator`; `process_mint_to` (521–582) only credits; `process_toggle_freeze_account` (713–753) toggles only byte 108 between `1` and `2`; `process_sync_native` (757–785) rejects non-native accounts.
- **Proved derivation from Round-16 contracts:** `nonPoolSplTokenCustodyRow_of_rawRules16` (`proofs/end-to-end/E2ESplRows.lean`) proves `NonPoolSplTokenCustodyRow` directly from `AspisVaultTransactionAccounting16.nonPool_accounting16` whenever the non-Pool root carries the Round-16 `Raw6` / `SPL_LEGACY_EXEC21.amountEffect3` / `RawRules16` decomposition and preserves `SafeAuthorityOwner` on `sv.authority`.
- **Witnesses and counterexample closure:** `nonPoolSplTokenCustodyRow_sat` and `nonPoolSplTokenCustodyRow_refutable` (`proofs/end-to-end/E2ESplRows.lean`); `probe4b_splR4_multisig_now_satisfies`, `probe4b_splR4_system_incinerator_now_satisfy`, and `probe5_spl2F2_third_program_authority_now_satisfies` (`proofs/end-to-end/E2ESplRepairProbes.lean`) prove that the 355-byte Multisig, `system`, `incinerator`, and third-program authority drain roots now satisfy repaired `NonPoolSplTokenCustodyRow`.

---

## SPL-R5: `RootPdaNonSignerRow`

**Location:** `proofs/end-to-end/E2ESplRows.lean` (`RootPdaNonSignerRow`).

### Plain-English explanation

Before executing a transaction's top-level instructions, Agave verifies every Ed25519 signature in the transaction header and sets `is_signer = true` on a top-level instruction's `AccountInfo` only for public keys whose Ed25519 signature verified. Because every valid SPL vault authority `sv.authority` is a canonical off-curve Pool PDA (`Canonical11 pool sv.authority`), no point on the Ed25519 curve corresponds to `sv.authority` and no valid Ed25519 signature can verify for `sv.authority`. SPL-R5 states that in every committed top-level instruction `.call _ infos ...`, any account entry in `infos` whose key equals `sv.authority` has `is_signer = false`. The Pool custody proof uses SPL-R5 to discharge the non-signer precondition of SPL-R3 clause (b) on `AS8D` deposit CPIs, whose account slice consists strictly of clones from the root Pool instruction's `infos`.

### Exact Lean definition

```lean
def RootPdaNonSignerRow (pool token system : solana_pubkey.Pubkey)
    (root : Execution21) : Prop :=
  match root with
  | .call _ infos _ _ _ _ _ =>
      ∀ sv, SplVaultSpecValid pool token system sv →
        ∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false
  | _ => True
```

### Source citations and witnesses

- **Agave transaction verification (`solana-sdk/src/transaction/mod.rs`, `Transaction::verify` with `ed25519_dalek`, and `solana-pubkey/src/lib.rs`, `Pubkey::find_program_address`):** `find_program_address` rejects every candidate that decompresses onto the Ed25519 curve, and `Transaction::verify` accepts a top-level signer only if its 32-byte public key decompresses to a valid Ed25519 curve point with a verifying signature.
- **Witnesses:** `rootPdaNonSignerRow_sat` and `rootPdaNonSignerRow_refutable` (`proofs/end-to-end/E2ESplRows.lean`).

---

## Non-vacuous joint satisfiability of SPL-R1 through SPL-R5

`spl_rows_jointly_satisfiable_unconditional` and `spl_rows_jointly_satisfiable_concrete` (`proofs/end-to-end/E2ESplNonVacuity.lean`) prove without conditional hypotheses that all five adopted rows `SPL-R1` through `SPL-R5` hold simultaneously on a single concrete `(execute, execCopyOne, u, s, v, w, lp)` runtime interpretation in which `execute` returns `.ok (.Ok (st a1.key, st a2.key))` on every in-bounds `(i1, i2)` pair, `execCopyOne` returns `.ok (.Ok (st a.key))` on every in-bounds index `idx`, and `spl_rows_jointly_satisfiable_concrete` uses a concrete `.call` root with non-empty `infos = [acc]` (`acc.is_signer = false`), closing `AUDIT-SPL-2.md` non-blocking note `SPL2-N1`.
