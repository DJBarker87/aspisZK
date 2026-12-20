# Independent Re-Audit of the V1 Legacy SPL Token Soundness Repair (`AUDIT-SPL-2`)

- **Verdict**: **FAIL** (two of the five narrowed proposed rows, `SPL-R2` and `SPL-R4`, are false on real Agave 4.2.1 and real legacy SPL Token `TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA`, with three new machine-checked Lean refutations in `proofs/end-to-end/audit/AuditSpl2Indep.lean`; in addition, the vault-authority genesis preconditions are assumed rather than proved from the pinned Pool `AS8I` code).
- **Audited branch / commit**: `e2e-spl2` at `4752eaafa28` (checked out on `e2e-audit-spl2`), repairing `docs/end-to-end/AUDIT-SPL.md` (`HOLD`).
- **Baselines**: native-SOL soundness release `0cc6729ce69`; frozen HVZK release pin `1b85fbcc301`.
- **Pinned upstream sources checked directly**:
  - Agave `4.2.1` (`solana-system-program 4.2.1`, `solana-transaction-context 4.2.1`, `solana-program-runtime 4.2.1`), `solana-transaction 4.1.5`, `solana-pubkey 2.4.0`.
  - Legacy SPL Token (`solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`): `program/src/processor.rs` (`1,347` lines, SHA-256 `400cdf9d6d5d18cb3cade83abda7ad4ffb3894ede5e29c189cf8fa2dfa5160a1`), `interface/src/instruction.rs`, `interface/src/state.rs`.
- **Independent probe module**: `proofs/end-to-end/audit/AuditSpl2Indep.lean` (SHA-256 `f9b2ce247e1c7a1aa4769219d87682cf3b91b42fab461d66ee82a020d0f26652`; `.olean` SHA-256 `e76cf8e4c0ce3b8c31d12185366c5cb5ffef5ab31a139b048b3ec32543066306`; compiled in `8.34 s`, `7,074,820 KiB` peak RSS, `0` swaps, `0` warnings, `0` `sorryAx`, importing zero prior audit or worker probe modules).

## Executive Summary and Ranked Findings

The repair on `e2e-spl2` closes all four findings reported in `docs/end-to-end/AUDIT-SPL.md` (`SPL-F1` foreign proxy CPI, `SPL-F2` Multisig and system/incinerator and signer-authority gaps, `SPL-F3` unbound mint/decimals in `BoundSplPayoutWitness`, and `SPL-F4` vacuous always-`Err` joint satisfiability). Every `AUDIT-SPL.md` counterexample now satisfies the narrowed rows (`AuditSpl2Indep.probe4_recheck_*`), all eight `E2ESpl` modules recompile cleanly from an empty object directory against the pinned objects, the axiom counts match `89` (`theoremA5_SPL`) and `114` (`theoremB6_SPL_*`) with zero forbidden axioms, and the sharp bounds remain `104.141939` bits (`A5-SPL`) and `103.102108` bits (`B6-SPL`).

Two of the narrowed rows nevertheless fail the faithfulness test on real Solana. Both `SPL-R2` (`TokenCpiOwnerWriteRow`) and `SPL-R4` (`NonPoolSplTokenCustodyRow`) remain false on real Agave `4.2.1` and real legacy `Tokenkeg`, and three independent machine-checked refutations in `AuditSpl2Indep.lean` exhibit concrete Solana transitions that violate them. Under the audit criterion that any row false on real Solana is a **FAIL**, the repair cannot be adopted until `SPL-R2` and `SPL-R4` are narrowed again and the vault-authority initialisation preconditions are bridged to the pinned Pool code.

| ID | Severity | Target | Summary | Machine-checked witness |
|---|---|---|---|---|
| **SPL2-F1** | **HIGH (Blocking / FAIL)** | `SPL-R2` (`TokenCpiOwnerWriteRow` clause (b), `SystemNonMultisigIx.allocateSeed`) | `SystemNonMultisigIx.allocateSeed` omits `owner ≠ token ∨ space.val ≠ 355`, and the docstring at `E2ESplRows.lean:560` falsely states that `allocate_with_seed` never changes `copied_owner`. In real Agave `solana-system-program-4.2.1/src/system_processor.rs:498-519`, `AllocateWithSeed` calls `allocate_and_assign` (`:137-147`), setting both `data_len = space` and `owner = owner`. Calling `allocate_with_seed(..., space = 355, owner = token)` converts a 0-byte System-owned account into a 355-byte `Tokenkeg`-owned account, falsifying `SPL-R2`. | `AuditSpl2Indep.probe5_new1_splR2_allocate_with_seed_refutes` |
| **SPL2-F2** | **HIGH (Blocking / FAIL)** | `SPL-R4` (`NonPoolSplTokenCustodyRow` + `SplVaultShape`) | `SplVaultShape` only requires `NotTokenMultisig token (st sv.authority)`, which holds whenever `(root.pre sv.authority).copied_owner = thirdProg` for any third program `thirdProg ∉ {pool, token, system}` with 0-byte data. On real Agave (`instruction_accounts.rs:91-111, 197-207`) and legacy `Tokenkeg` (`processor.rs:172-212, 227-341, 989-1023`), a single committed `NoPool44` root calling `thirdProg` can resize `sv.authority` to `355` zero bytes without any signature, assign `sv.authority` to `token` without any signature, CPI `Tokenkeg::InitializeMultisig2(m=1, signers=[attacker])` without any signature on `sv.authority`, and CPI `Tokenkeg::Transfer` to drain `sv.vaultKey` to zero. | `AuditSpl2Indep.probe5_new2_splR4_third_program_authority_reassign_and_drain_refutes` |
| **SPL2-F3** | **MEDIUM (Blocking on total Agave model)** | `SPL-R2` (`TokenCpiOwnerWriteRow` clause (c)) | Clause (c) (`E2ESplRows.lean:668-673`) quantifies universally over `before` without requiring `(before target).copied_data.deref.val.length = 0` or that `allocate` succeeded. On real Agave (`system_processor.rs:93, 117-135`), if `before target` is a 355-byte System-owned account, `allocate(target, 165)` fails with `AccountAlreadyInUse` while `assign(target, token)` has no empty-data check and succeeds, turning `target` into a 355-byte `token`-owned account. | `AuditSpl2Indep.probe5_new3_splR2c_prefilled_355_system_account_refutes` |
| **SPL2-F4** | **MEDIUM (Preconditions assumed, not proved)** | Requirement 2 (`SplVaultSpecValid`, genesis `SplVaultShape`) | Preservation of `NotTokenMultisig` across Pool instructions and CPI target provenance are proved from `AspisX2`, whereas `SplVaultSpecValid` (`Initial11`, `Canonical11`, `sv.authority ≠ system`, `sv.authority ≠ incinerator`) and genesis `SplVaultShape` remain unproved hypotheses on `theoremA5_SPL`, `theoremB6_SPL_*`, and `ValidSplWithdrawalExecutes`. No Lean theorem derives `Initial11` or `Canonical11` from the pinned Pool `AS8I` implementation (`initialize_vault_account` / `require_initialized_empty_vault_copy_v1`), even though the Rust code enforces both. | `E2ESplTheoremA5.lean:532-533`, `E2ESplTheoremB6.lean:380-382`, `E2ESplRepairProbes.lean:765-776` |
| **SPL2-N1** | **LOW (Nit)** | `E2ESplTheoremB6.lean:194-196`, `E2ESplNonVacuity.lean:1477-1495` | `theoremB6_SPL_unified` docstring still refers to "four" proposed rows instead of five (`SPL-R5` is omitted from the docstring though present in the type). `spl_rows_jointly_satisfiable_concrete` uses `r = .atom st st`, making `SPL-R5` hold trivially; `AuditSpl2Indep.probe5_new4_spl_rows_joint_sat_nonvacuous_call_root` confirms non-vacuous joint satisfiability on a `.call` root with non-empty `infos`. | `AuditSpl2Indep.probe5_new4_spl_rows_joint_sat_nonvacuous_call_root` |

### Summary of Row Recommendations for the Owner

| Row | Lean name | Recommendation | Faithfulness on real Agave 4.2.1 + legacy `Tokenkeg` (`3d53b934...`) |
|---|---|---|---|
| **SPL-R1** | `SignedCopyTwoCpiReadbackRow32` | **ADOPT** | **True.** Matches Agave `update_caller_account` and `programs/aspis-pool/src/account_write.rs:194-225`. |
| **SPL-R2** | `TokenCpiOwnerWriteRow` | **NARROW** | **False as written** (`SPL2-F1` on `allocateSeed`; `SPL2-F3` on clause (c)). Straightforward two-line narrowing makes it true. |
| **SPL-R3** | `SplTokenProgramPoolCpiRow` | **ADOPT** | **True.** Clauses (a), (b), and (c) match legacy `Tokenkeg` `3d53b934...` once `NotTokenMultisig` and non-signer `infos` are included. |
| **SPL-R4** | `NonPoolSplTokenCustodyRow` | **NARROW** | **False as written** (`SPL2-F2` third-program authority hijack and drain). Narrowing `SplVaultShape` to restrict `sv.authority`'s owner to `{system, pool}` (or `system` alone) closes it. |
| **SPL-R5** | `RootPdaNonSignerRow` | **ADOPT** | **True.** Matches Agave `Transaction::verify` (`ed25519_dalek`) and off-curve `Pubkey::find_program_address` when quantified over committed top-level transaction instructions `r ∈ t.1.instructions`. |

---

## 1. Row-by-Row Audit of `SPL-R1` through `SPL-R5`

### Supporting Definitions (`E2ESplRows.lean:71-139, 564-583`)

```lean
def SOLANA_INCINERATOR_ID : Result solana_pubkey.Pubkey :=
  solana_pubkey.Pubkey.from_str_const (toStr "1nc1nerator11111111111111111111111111111111")

def NotTokenMultisig (token : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) : Prop :=
  ¬ (a.copied_owner = token ∧ a.copied_data.deref.val.length = 355)

def SplVaultSpecValid (pool token system : solana_pubkey.Pubkey) (sv : SplVaultSpec) : Prop :=
  Initial11 token sv.mint sv.authority sv.initial ∧
  Canonical11 pool sv.authority ∧
  sv.authority ≠ system ∧
  (∀ inc, SOLANA_INCINERATOR_ID = .ok inc → sv.authority ≠ inc)

def SplVaultShape (token : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (st : PhysicalAccountState) : Prop :=
  (st sv.vaultKey).copied_owner = token ∧
  custodyConfigurationBytes (st sv.vaultKey) = custodyConfigurationBytes sv.initial ∧
  Live11 (st sv.vaultKey) ∧
  NotTokenMultisig token (st sv.authority)
```

### 1.1 `SPL-R1` — `SignedCopyTwoCpiReadbackRow32`

**Exact Lean text (`E2ESplRows.lean:412-454`)**:

```lean
def SignedCopyTwoCpiReadbackRow32For {R : Type}
    (execute : SignedCopyTwoSemantics)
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
       | _ => True) ∧
      SignedCopyTwoCpiReadbackRow32For execute u s v w lp (effect32 u s v w lp st e) rest

def SignedCopyTwoCpiReadbackRow32 {R : Type}
    (execute : SignedCopyTwoSemantics)
    (u : InvocationPostState) (s : SignedInvocationPostState)
    (v : InvocationPostState) (w : WriteDataPostState)
    (lp : TransferLamportsPostState) :
    PhysicalAccountState → List (Entry32 R) → Prop :=
  SignedCopyTwoCpiReadbackRow32For execute u s v w lp
```

**Source verification**:
- In Agave `solana-program-runtime-4.2.1/src/cpi.rs` (`cpi_common`, `update_caller_account`), when a cross-program invocation succeeds with `Ok(())`, the runtime writes each callee-updated account's owner, lamports, and data back into the caller's `AccountInfo` slice before returning control to the caller.
- In `programs/aspis-pool/src/account_write.rs:194-225`, `invoke_signed_copy_two_v1` invokes `solana_program::program::invoke_signed(instruction, account_infos, signers_seeds)` and immediately reads `copy_account_v1` from `account_infos[first_index]` and `account_infos[second_index]`.
- The row is the exact two-account counterpart of the already-adopted `SignedCopyCpiReadbackRow32` (13 December) and `SignedCopyOwnerAndAccountReadbackRow32` (19 December). No counterexample exists on real Solana.

**Recommendation**: **ADOPT**

**Plain-English description for the owner**:
When the Aspis pool asks the Solana runtime to execute a signed cross-program call to the SPL Token program during a withdrawal, the pool reads back the updated vault token account and destination token account directly from the runtime's account buffers. This assumption states that those two copies match the real post-call account state maintained by the Solana runtime, covering owner, lamports, and account bytes for both accounts. This assumption is the exact two-account twin of the single-account readback assumptions already adopted for native SOL pools.

---

### 1.2 `SPL-R2` — `TokenCpiOwnerWriteRow`

**Exact Lean text (`E2ESplRows.lean:564-583, 650-673`)**:

```lean
inductive SystemNonMultisigIx (token : solana_pubkey.Pubkey)
    (ix : solana_instruction.Instruction) : Prop where
  | transfer (payer account : solana_pubkey.Pubkey) (lamports : U64)
      (h : solana_system_interface.instruction.transfer payer account lamports = .ok ix)
  | allocate (account : solana_pubkey.Pubkey) (space : U64)
      (h : solana_system_interface.instruction.allocate account space = .ok ix)
  | allocateSeed (account base : solana_pubkey.Pubkey) (seed : Str) (space : U64) (owner : solana_pubkey.Pubkey)
      (h : solana_system_interface.instruction.allocate_with_seed account base seed space owner = .ok ix)
  | create (payer account : solana_pubkey.Pubkey) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner ≠ token ∨ space.val ≠ 355)
      (h : solana_system_interface.instruction.create_account payer account lamports space owner = .ok ix)
  | assign (account owner : solana_pubkey.Pubkey)
      (hNe : owner ≠ token)
      (h : solana_system_interface.instruction.assign account owner = .ok ix)
  | createSeed (payer account base : solana_pubkey.Pubkey) (seed : Str) (lamports space : U64) (owner : solana_pubkey.Pubkey)
      (hOk : owner ≠ token ∨ space.val ≠ 355)
      (h : solana_system_interface.instruction.create_account_with_seed payer account base seed lamports space owner = .ok ix)
  | assignSeed (account base : solana_pubkey.Pubkey) (seed : Str) (owner : solana_pubkey.Pubkey)
      (hNe : owner ≠ token)
      (h : solana_system_interface.instruction.assign_with_seed account base seed owner = .ok ix)

def TokenCpiOwnerWriteRow (token system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  system ≠ token →
  (∀ ix before key, (before key).copied_owner = token → ix.program_id = system →
    (∀ infos,
      (u ix infos before key).copied_owner = (before key).copied_owner ∧
      (u ix infos before key).copied_data = (before key).copied_data) ∧
    (∀ infos seeds,
      (s ix infos seeds before key).copied_owner = (before key).copied_owner ∧
      (s ix infos seeds before key).copied_data = (before key).copied_data)) ∧
  (∀ ix before key, ix.program_id = system → SystemNonMultisigIx token ix →
    NotTokenMultisig token (before key) →
    (∀ infos, NotTokenMultisig token (u ix infos before key)) ∧
    (∀ infos seeds, NotTokenMultisig token (s ix infos seeds before key))) ∧
  (∀ target space ixAlloc ixAssign before key infos1 seeds1 infos2 seeds2,
    solana_system_interface.instruction.allocate target space = .ok ixAlloc →
    solana_system_interface.instruction.assign target token = .ok ixAssign →
    space.val ≠ 355 →
    NotTokenMultisig token (before key) →
    NotTokenMultisig token (s ixAssign infos2 seeds2 (s ixAlloc infos1 seeds1 before) key))
```

**Rerun of prior `AUDIT-SPL.md` counterexample**:
- `AuditSpl2Indep.probe4_recheck_proxy_cpi_vs_splR2` confirms that the foreign proxy-CPI counterexample (`SPL-F1`, invoking `proxy ≠ system, token` which CPIs `Tokenkeg`) now satisfies narrowed `SPL-R2`. Clause (a) is restricted to `ix.program_id = system`, and real Agave `solana-system-program-4.2.1/src/system_processor.rs` makes zero nested CPIs and modifies only accounts owned by `system`, so clause (a) is faithful to real Agave.

**New independent counterexamples refuting narrowed `SPL-R2`**:

1. **Counterexample 1 (`SPL2-F1`, BLOCKING) — `allocate_with_seed` mutates `copied_owner` in real Agave**:
   - The docstring at `E2ESplRows.lean:560` asserts that `allocate_with_seed` never changes `copied_owner`, and `SystemNonMultisigIx.allocateSeed` (`E2ESplRows.lean:570-571`) omits the guard `owner ≠ token ∨ space.val ≠ 355`.
   - Reading real Agave `solana-system-program-4.2.1/src/system_processor.rs:498-519` directly shows the opposite:
     ```rust
     SystemInstruction::AllocateWithSeed { base, seed, space, owner } => {
         let address = Address::create(&base, &seed, &owner, invoke_context)?;
         allocate_and_assign(
             &mut to, &address, space, &owner, &signers, invoke_context,
         )
     }
     ```
     And `allocate_and_assign` (`system_processor.rs:137-147`) runs both `allocate(to, address, space, signers, invoke_context)` and `assign(to, address, owner, signers, invoke_context)`, setting both `data_len = space` and `owner = owner`.
   - Consequently, calling `allocate_with_seed(key, base, seed, 355, token)` on a 0-byte System-owned account `key` (which satisfies `NotTokenMultisig token`) produces a 355-byte `token`-owned account, violating `NotTokenMultisig token` in a single System CPI.
   - `AuditSpl2Indep.probe5_new1_splR2_allocate_with_seed_refutes` proves in Lean that on a real-Agave-faithful `(u, s)` obeying clause (a), `¬ TokenCpiOwnerWriteRow token system u s`.
   - **Surgical fix**: add `(hOk : owner ≠ token ∨ space.val ≠ 355)` to `SystemNonMultisigIx.allocateSeed`. In the pinned Pool (`programs/aspis-pool/src/processor.rs:915`), `allocate_with_seed` is called only with `owner = pool ≠ token` and `space = 208 ≠ 355`, so `E2ESplDispatchExhaustiveness.lean` discharges the new guard immediately.

2. **Counterexample 3 (`SPL2-F3`, BLOCKING on total-function Agave models) — `allocate(target, 165); assign(target, token)` on a pre-existing 355-byte System account**:
   - Clause (c) (`E2ESplRows.lean:668-673`) quantifies universally over every pre-state `before` without checking that `(before target).copied_data.deref.val.length = 0` or that `allocate` returned `Ok(())`.
   - In real Agave (`solana-system-program-4.2.1/src/system_processor.rs:93`), `allocate` rejects any account with `!to.get_data().is_empty()` (`SystemError::AccountAlreadyInUse`), leaving `target` untouched when modelled as a total transition function `s : SignedInvocationPostState`. In contrast, `assign` (`system_processor.rs:117-135`) has **no** empty-data check and reassigns any System-owned account to `owner = token` regardless of its existing byte length.
   - Thus, starting from a 355-byte System-owned account `before target` (which satisfies `NotTokenMultisig token`), `s ixAlloc ... before` leaves `target` as a 355-byte System-owned account, and `s ixAssign ...` reassigns it to `token`, producing a 355-byte `token`-owned account.
   - `AuditSpl2Indep.probe5_new3_splR2c_prefilled_355_system_account_refutes` proves in Lean that on a total-function Agave model satisfying both clause (a) and clause (b), `¬ TokenCpiOwnerWriteRow token system u s`.
   - **Surgical fix**: require `(before target).copied_data.deref.val.length = 0` (or require `ans1 = .Ok ()` via a result-indexed clause, matching `SplSafeCallLog.allocAssignToken` which currently leaves `ans1` and `ans2` unconstrained at `E2ESplDispatchExhaustiveness.lean:98`, even though `splSafe_create_pda_token_ok` only enters `assign` after `allocate` returned `Continue ()`). On the Pool's `initialize_vault_account` pre-funded branch (`processor.rs:986-1013`), `vault_info.data_is_empty()` is explicitly checked before `allocate(165)` and `assign(token)`.

**Recommendation**: **NARROW** (do not adopt in current form).

**Plain-English description for the owner**:
When the Aspis pool creates its own marker, checkpoint, or vault accounts, the pool invokes the Solana System program. This assumption states that those System program calls never alter an existing SPL Token account and never turn any account into a 355-byte SPL Token multisig account. As currently written, the assumption omits two checks that real Solana enforces, because `allocate_with_seed` sets both the byte length and the new owner in one call and must exclude owner equal to the SPL Token program with length 355, while the two-step allocate-then-assign rule must require the target account to start with zero bytes because Solana's `assign` instruction accepts non-empty System accounts. Once those two guards are added, the assumption accurately describes the Solana System program.

---

### 1.3 `SPL-R3` — `SplTokenProgramPoolCpiRow`

**Exact Lean text (`E2ESplRows.lean:743-772`)**:

```lean
def SplTokenProgramPoolCpiRow (pool token system : solana_pubkey.Pubkey)
    (u : InvocationPostState) (s : SignedInvocationPostState) : Prop :=
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos st, ix.program_id = token → ix.data.slice.val.head? = some 18#u8 →
      SplVaultShape token sv st →
      ((u ix infos st sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
       (u ix infos st sv.vaultKey).copied_data = (st sv.vaultKey).copied_data ∧
       NotTokenMultisig token (u ix infos st sv.authority)) ∧
      ∀ seeds,
        (s ix infos seeds st sv.vaultKey).copied_owner = (st sv.vaultKey).copied_owner ∧
        (s ix infos seeds st sv.vaultKey).copied_data = (st sv.vaultKey).copied_data ∧
        NotTokenMultisig token (s ix infos seeds st sv.authority)) ∧
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos st, ix.program_id = token → ix.data.slice.val.head? = some 12#u8 →
      (∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false) →
      SplVaultShape token sv st →
      SplVaultShape token sv (u ix infos st) ∧
      splVaultAmount (st sv.vaultKey) ≤ splVaultAmount (u ix infos st sv.vaultKey)) ∧
  (∀ sv, SplVaultSpecValid pool token system sv →
    ∀ ix infos seeds st, ix.program_id = token → ix.data.slice.val.head? = some 12#u8 →
      SplVaultShape token sv st →
      SplVaultShape token sv (s ix infos seeds st) ∧
      (metaKey1 ix 0 ≠ some sv.vaultKey →
        splVaultAmount (st sv.vaultKey) ≤ splVaultAmount (s ix infos seeds st sv.vaultKey)))
```

**Source verification (`solana-program/token` commit `3d53b934b90d5b5d5716553fbcbf63aa20a07c70`)**:
- **Opcode tags (`interface/src/instruction.rs`)**: tag `18` is `InitializeAccount3`, tag `12` is `TransferChecked`, `Account::LEN = 165`, `Multisig::LEN = 355`.
- **Clause (a) (Tag 18, `InitializeAccount3`)**: `program/src/processor.rs:83-142` (`_process_initialize_account`). Checks `account.is_initialized()` (`state != AccountState::Uninitialized`, so both `Initialized` [1] and `Frozen` [2] fail with `TokenError::AlreadyInUse`) and `data_len() == 165`. It writes only a 165-byte `Account` record and never reallocates an account or writes a 355-byte `Multisig`, so it preserves both `sv.vaultKey`'s owner/data and `NotTokenMultisig token (st sv.authority)`.
- **Clause (b) (Unsigned tag 12, `TransferChecked` via `invoke`)**: `program/src/processor.rs:227-341` (`process_transfer`) and `:989-1023` (`validate_owner`).
  - Only modifies `source_account.amount` (bytes `[64..72]`) and `destination_account.amount` (and lamports only if `is_native`, which `Initial11` excludes), and never modifies `copied_owner`, `custodyConfigurationBytes`, `state`, or any account's byte length. Hence `SplVaultShape` is preserved.
  - Because `sv.vaultKey` is clean (`has_delegate = false`, `delegated_amount = 0`), a debit of `sv.vaultKey` requires `validate_owner(token, &sv.authority, authority_info, ...)` to pass.
  - Under `NotTokenMultisig token (st sv.authority)` (inside `SplVaultShape`), `validate_owner` skips the Multisig branch (`processor.rs:998`: `owner == program_id && data_len() == Multisig::get_packed_len()` is false) and requires `authority_info.is_signer == true` (`processor.rs:1016-1018`).
  - Under an unsigned `invoke` (`u`), Agave supplies zero PDA signer seeds, so `authority_info.is_signer` can be `true` only if inherited from `infos` (`solana-program-runtime-4.2.1/src/cpi.rs:582-607`), which the hypothesis `∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false` excludes.
- **Clause (c) (Signed tag 12, `TransferChecked` via `invoke_signed`)**: `process_transfer` only subtracts from `source_account_info` at account index `0` (`next_account_info` first element, `:242`) and adds to `destination_account_info` at index `2` (or `1` for unchecked). When `metaKey1 ix 0 ≠ some sv.vaultKey`, `sv.vaultKey` is not the source and cannot be debited; self-transfer (`source == destination`) leaves amount unchanged (`:277`).
- **Rerun of prior `AUDIT-SPL.md` counterexample**: `AuditSpl2Indep.probe4_recheck_multisig_or_signer_vs_splR3b` confirms that an unsigned tag-12 debit when `sv.authority` is a 355-byte Multisig or carries `is_signer = true` in `infos` now satisfies narrowed `SPL-R3(b)`.
- **Note on `SPL-R3` interaction with `SPL-R4`**: `SPL-R3` assumes `NotTokenMultisig token (st sv.authority)` via `SplVaultShape`. Narrowing `SplVaultShape` to fix `SPL2-F2` (`SPL-R4`) only strengthens the precondition of `SPL-R3` and keeps `SPL-R3` true on real Solana.

**Recommendation**: **ADOPT**

**Plain-English description for the owner**:
The Aspis pool calls the legacy SPL Token program using only `InitializeAccount3` when setting up a new vault and `TransferChecked` when moving tokens on a deposit or withdrawal. This assumption records the behaviour of those two SPL Token instructions on an initialised, non-native token account that has no delegate and no close authority. Calling `InitializeAccount3` cannot overwrite a vault that is already live, an unsigned `TransferChecked` cannot debit a vault when the vault authority is neither a 355-byte token multisig nor a transaction signer, and a signed `TransferChecked` cannot debit a vault unless that vault is named as the source account at index zero. Every part of this behaviour matches the pinned legacy SPL Token source code.

---

### 1.4 `SPL-R4` — `NonPoolSplTokenCustodyRow`

**Exact Lean text (`E2ESplRows.lean:854-858`)**:

```lean
def NonPoolSplTokenCustodyRow (pool token system : solana_pubkey.Pubkey)
    (root : Execution21) : Prop :=
  NoPool44 pool root →
    ∀ sv, SplVaultSpecValid pool token system sv →
      NonDebitingSplTransition token sv root.pre root.post
```

where `NonDebitingSplTransition token sv b a` (`E2ESplRows.lean:274-278`) is:

```lean
def NonDebitingSplTransition (token : solana_pubkey.Pubkey) (sv : SplVaultSpec)
    (b a : PhysicalAccountState) : Prop :=
  SplVaultShape token sv b →
    SplVaultShape token sv a ∧
    splVaultAmount (b sv.vaultKey) ≤ splVaultAmount (a sv.vaultKey)
```

**Rerun of prior `AUDIT-SPL.md` counterexamples**:
- `AuditSpl2Indep.probe4_recheck_multisig_vs_splR4` confirms that a 355-byte `Tokenkeg` Multisig authority draining `sv.vaultKey` under `NoPool44` now satisfies narrowed `SPL-R4`.
- `AuditSpl2Indep.probe4_recheck_system_incinerator_vs_splR4` confirms that a `system` or `incinerator` authority burned/closed under `NoPool44` now satisfies narrowed `SPL-R4`.

**NEW BLOCKING COUNTEREXAMPLE (`SPL2-F2`) — Third-program authority hijack, Multisig creation, and vault drain in a single `NoPool44` root**:

The docstring at `E2ESplRows.lean:836-838` claims:
> *"no non-Pool call tree (`NoPool44`) can supply a signature for the canonical off-curve Pool PDA `sv.authority` to assign it to `token` or allocate a 355-byte Multisig."*

**That claim is FALSE on real Agave `4.2.1` + real legacy `Tokenkeg` (`3d53b934...`).**

Why it fails:
1. `SplVaultShape token sv root.pre` (`E2ESplRows.lean:133-138`) only requires `NotTokenMultisig token (root.pre sv.authority)`, i.e. `¬ (copied_owner = token ∧ data_len = 355)`.
2. Any account owned by a third program `thirdProg ∉ {pool, token, system}` with 0-byte data satisfies `NotTokenMultisig token` and therefore satisfies `SplVaultShape token sv root.pre`.
3. Under real Agave `solana-transaction-context-4.2.1/src/instruction_accounts.rs`:
   - `BorrowedInstructionAccount::set_data_length(&mut self, new_length: usize)` (`instruction_accounts.rs:197-207`) checks only `can_data_be_resized` (owner equals current program `thirdProg`, writable, non-executable, within `MAX_PERMITTED_DATA_INCREASE`). It **does NOT require `is_signer`** and zero-fills the newly allocated `355` bytes.
   - `BorrowedInstructionAccount::set_owner(&mut self, pubkey: &[u8])` (`instruction_accounts.rs:91-111`) checks only `is_owned_by_current_program()` (`thirdProg`), `is_writable()`, `!is_executable()`, and `is_zeroed()` (true for the 355 zero bytes). It **does NOT require `is_signer`**.
4. Inside the **same** committed `NoPool44` root transaction invoking `thirdProg` (which never invokes `pool`):
   - Step 1: `thirdProg` calls `sv.authority.resize(355)` (no signature needed; data is 355 zero bytes).
   - Step 2: `thirdProg` calls `sv.authority.assign(&Tokenkeg)` (no signature needed; data is all zeros).
   - Step 3: `thirdProg` invokes CPI `Tokenkeg::InitializeMultisig2(m = 1, signers = [attacker])` (`processor.rs:172-212`). `process_initialize_multisig` unpacks the 355-byte zeroed `multisig_info` (`is_initialized == false`), checks **zero** signer requirement on `multisig_info` itself, and writes a valid 1-of-1 `Multisig` with signer `attacker`.
   - Step 4: `thirdProg` invokes CPI `Tokenkeg::Transfer(source = sv.vaultKey, dest = attacker_ata, authority = sv.authority, signers = [attacker])` (`processor.rs:227-341, 989-1023`). `validate_owner` sees `sv.authority.owner == Tokenkeg` and `sv.authority.data_len() == 355`, enters the Multisig branch, verifies `attacker.is_signer == true`, and **drains `sv.vaultKey` to zero**.
5. The root instruction has `program_id = thirdProg ≠ pool` and zero nested calls to `pool`, so `NoPool44 pool root` holds. `SplVaultSpecValid` and `SplVaultShape token sv root.pre` both hold. Yet `root.post` leaves `sv.authority` as a 355-byte `Tokenkeg` Multisig (violating `NotTokenMultisig`) and leaves `splVaultAmount (root.post sv.vaultKey) = 0 < splVaultAmount (root.pre sv.vaultKey)`.
6. `AuditSpl2Indep.probe5_new2_splR4_third_program_authority_reassign_and_drain_refutes` formalises this exact single-root transition in Lean and proves `¬ NonPoolSplTokenCustodyRow pool token system root`.

**Additional subtlety with cross-program PDAs and `create_with_seed`**:
Even if `(root.pre sv.authority).copied_owner = system`, an unallocated System-owned account at `sv.authority` could only be reassigned by the System program if `sv.authority` signs. Because `sv.authority` is an off-curve Pool PDA, it has no Ed25519 private key. On real Solana, the only remaining ways a non-Pool root could ever make `sv.authority` sign for the System program are (i) a SHA-256 collision producing `sv.authority` as a PDA of some other program `X ≠ pool`, or (ii) a SHA-256 collision producing `sv.authority` via `Pubkey::create_with_seed(base, seed, owner)` where `base` signs (`system_processor.rs:498-519`, `create_account_with_seed` / `allocate_with_seed` / `assign_with_seed`). Both are SHA-256 second-preimage / collision events (negligible in the ROM, and already covered by the SHA-256 security domain if `sv.authority` is excluded from collisions, or explicitly stated as part of the PDA non-collision scope). By contrast, `SPL2-F2` requires **zero cryptographic break**: `SplVaultShape` directly allows `(root.pre sv.authority).copied_owner = thirdProg`.

**Surgical fix for `SPL2-F2`**:
Strengthen the fourth conjunct of `SplVaultShape` (`E2ESplRows.lean:138`) from `NotTokenMultisig token (st sv.authority)` to:
```lean
def SafeAuthorityOwner (pool token system : solana_pubkey.Pubkey)
    (a : account_write.AccountCopyV1) : Prop :=
  a.copied_owner = system ∨ a.copied_owner = pool ∨
  (a.copied_owner = token ∧ a.copied_data.deref.val.length ≠ 355)
```
(or even simpler, `(st sv.authority).copied_owner = system`, provided `sv.authority` is proved disjoint from Pool-owned/Token-owned accounts created by the Pool). Under `SafeAuthorityOwner`:
- If `owner = system`: only the System program can modify `sv.authority`, and System program `allocate`/`assign`/`create_account` require `sv.authority` to sign (impossible under `NoPool44` for an off-curve Pool PDA up to SHA-256 cross-program PDA / `create_with_seed` collision).
- If `owner = pool`: `NoPool44` guarantees `pool` is never invoked, so Agave's owner-write rule forbids modifying `sv.authority`'s owner or data.
- If `owner = token` with `len ≠ 355`: legacy `Tokenkeg` never reallocates an account or reassigns its owner, so `len` stays `≠ 355` and `sv.authority` can never become a 355-byte Multisig.
- Every Pool instruction in `E2ESplDispatchExhaustiveness.lean` only assigns accounts to `pool` or to `token` with `space = 165 ≠ 355` (once `SPL2-F1` and `SPL2-F3` are fixed), so `SafeAuthorityOwner` is preserved across all Pool instructions with minimal proof delta.

**Recommendation**: **NARROW** (do not adopt in current form).

**Plain-English description for the owner**:
Any Solana transaction that does not invoke the Aspis pool must leave an Aspis SPL token vault's ownership, configuration, and authority invariant intact and must never reduce the vault's token balance. As currently written, the vault invariant only checks that the vault authority is not already a 355-byte SPL Token multisig account. This weak check leaves a concrete hole on real Solana, because if the vault authority account is owned by any third program, that third program can resize the account to 355 zero bytes and assign the account to the SPL Token program without any signature, initialise a 1-of-1 multisig controlled by an attacker, and drain the entire vault in a single non-pool transaction. Narrowing the vault invariant so that the vault authority must be owned by the System program, the Aspis pool itself, or the SPL Token program with byte length not equal to 355 closes this attack, leaving only SHA-256 collisions with cross-program PDAs or seeded addresses outside the runtime check.

---

### 1.5 `SPL-R5` — `RootPdaNonSignerRow`

**Exact Lean text (`E2ESplRows.lean:936-942`)**:

```lean
def RootPdaNonSignerRow (pool token system : solana_pubkey.Pubkey)
    (root : Execution21) : Prop :=
  match root with
  | .call _ infos _ _ _ _ _ =>
      ∀ sv, SplVaultSpecValid pool token system sv →
        ∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false
  | _ => True
```

**Source verification**:
- In Agave `solana-transaction-4.1.5/src/lib.rs` (`Transaction::verify` / `verify_with_results`), every account marked `is_signer = true` in the top-level transaction message must carry a valid Ed25519 signature over the serialized message checked by `ed25519_dalek`.
- In `solana-pubkey-2.4.0/src/lib.rs` (`Pubkey::try_find_program_address` / `create_program_address`), every canonical PDA (`Canonical11 pool sv.authority`) is checked to be **not** on the Ed25519 curve (`!bytes_are_curve_point(&hash)`).
- Because Ed25519 signature verification decompresses the public key to a curve point and rejects any 32-byte key not on the curve, no valid Ed25519 signature can exist for `sv.authority`.
- In `theoremA5_SPL` (`E2ESplTheoremA5.lean:527-528`) and `theoremB6_SPL_*` (`E2ESplTheoremB6.lean:374-375`), `RootPdaNonSignerRow` is quantified strictly over top-level committed transaction instructions (`∀ r ∈ t.1.instructions`), never over nested CPI frames (where `invoke_signed` legitimately elevates `is_signer = true` for `sv.authority`).
- **One scope observation (informational, not a failure)**: `SPL-R5` is used on `AS8D` deposit Pool roots (`E2ESplVaultCustody.lean:1600-1616`) to discharge `SPL-R3(b)`'s `∀ a ∈ infos.val, a.key = sv.authority → a.is_signer = false` precondition. Because the Pool's deposit handler (`processor::process_deposit_v1`) only clones `AccountInfo` handles from the root instruction's `accounts` slice via `rows.clone` (`CloneInfo12`, already adopted) and passes them to `invoke` (never `invoke_signed`), the cloned handles inherit `is_signer = false` from the root.

**Recommendation**: **ADOPT**

**Plain-English description for the owner**:
Every Aspis SPL token vault is controlled by a canonical program-derived address computed off the Ed25519 curve, which has no corresponding private key. This assumption states that in any committed top-level Solana transaction instruction, no account handle matching a valid vault authority can carry the transaction signer flag set to true. Because the Solana validator checks an Ed25519 signature for every top-level transaction signer and rejects public keys that lie off the curve, this property holds unconditionally on real Solana.

---

## 2. Audit of Requirement 2: Are Vault-Authority Preconditions Proved from Pinned Pool Code or Assumed?

**Result: PARTIAL — Preservation across Pool instructions and CPI target provenance are PROVED from `AspisX2`, but genesis `SplVaultSpecValid` and initial `SplVaultShape` are ASSUMED, not proved from the pinned Pool `AS8I` code (`SPL2-F4`).**

Concrete breakdown of every precondition in the repair:

| Precondition | Status in `e2e-spl2` | Exact location and assessment |
|---|---|---|
| Pool never emits foreign proxy CPIs (`program_id = system` or `program_id = token` with tag `18`/`12`) | **PROVED from `AspisX2`** | `E2ESplDispatchExhaustiveness.lean`: `splSafe_initialize_vault_account_ok`, `deposit_identity_token_tag12`, `spl_nonterminal_preserves`, `spl_settle_single_step`. Covers `AS8I`, `AS8D`, `AS8C`, `ASQ8`. (Note: `splSafe_create_pda_token_ok` must be updated once `SPL2-F1` and `SPL2-F3` tighten `SPL-R2`.) |
| Pool `AS8D` deposit CPI passes only cloned root `infos` (preserving `a.is_signer = false` from `SPL-R5`) | **PROVED from `AspisX2` + adopted `CloneInfo12`** | `E2ESplVaultCustody.lean:1600-1616` (`spl_deposit_nondebiting_and_shape`). |
| Preservation of `NotTokenMultisig` across every Pool instruction (`AS8I`, `AS8D`, `AS8C`, `ASQ8`), `preprocess13`, `FailedTransactionRow43`, `transferLamports`, `writeData` | **PROVED** (modulo `SPL2-F1` and `SPL2-F3` inside `SPL-R2`) | `E2ESplRows.lean:307-406`, `E2ESplVaultCustody.lean:1770-1820` (`spl_sequence_preserves_shape`). |
| `SplVaultSpecValid pool token system sv` (`Initial11`, `Canonical11`, `sv.authority ≠ system`, `sv.authority ≠ incinerator`) | **ASSUMED as hypothesis** | `theoremA5_SPL` (`E2ESplTheoremA5.lean:532`), `theoremB6_SPL_unified` (`E2ESplTheoremB6.lean:380`), `theoremB6_SPL_inMemory`, and `ValidSplWithdrawalExecutes` (`E2ESplNonVacuity.lean:278`). |
| Initial `SplVaultShape token sv (initialState H)` (including `NotTokenMultisig` on `sv.authority` at post-init) | **ASSUMED as hypothesis** | `theoremA5_SPL` (`E2ESplTheoremA5.lean:533`), `theoremB6_SPL_unified` (`E2ESplTheoremB6.lean:381-382`), `ValidSplWithdrawalExecutes` (`E2ESplNonVacuity.lean:284, 296`). |
| `probe_real_aspis_genesis_authority_valid` (`E2ESplRepairProbes.lean:765-776`) | **Tautological wrapper** | Takes all six facts (`hInit`, `hCanon`, `hNeSys`, `hNeInc`, `hVault`, `hAuthGenesis`) as hypotheses and returns their conjunction; does not inspect `AspisX2` Pool `AS8I` code. |

### Why this gap is real and how to close it from pinned Pool code

1. **What the pinned Pool Rust code actually enforces at `AS8I` (`programs/aspis-pool/src/processor.rs:986-1013, 1169-1186`)**:
   - `processor::initialize_vault_account` derives `vault_authority` using `vault::derive_vault_authority_pda_v1(program_id, master_key)` (`find_program_address` with seed `b"vault_authority"`), creating a canonical off-curve Pool PDA (`Canonical11`).
   - It creates/allocates a 165-byte `Tokenkeg`-owned vault account, invokes `Tokenkeg::InitializeAccount3` with `(sv.mint, sv.authority)`, and verifies the resulting account with `vault::require_initialized_empty_vault_copy_v1`, which checks `copied_owner == Tokenkeg`, `parse_legacy_token_account_v1` (length `165`, `state == 1`, `mint == sv.mint`, `authority == sv.authority`, `has_delegate == false`, `delegated_amount == 0`, `is_native == false`, `has_close_authority == false`, `amount == 0`).
   - That directly implies `Initial11` and `Canonical11` from the `AspisX2` translation of `AS8I` plus the already-adopted `SignedCopyOwnerAndAccountReadbackRow32` (19 December). No Lean lemma in `e2e-spl2` currently proves this derivation from `SourceStartClean` / `AS8I`.
2. **Cryptographic asymmetry between `sv.authority ≠ system` and `sv.authority ≠ incinerator` (verified in Python against Ed25519)**:
   - `system_program::id()` = `[0u8; 32]` **IS** a valid compressed Ed25519 curve point (`y = 0`, `x^2 = -1/d = 1 mod p` is a quadratic residue modulo `2^255 - 19`, verified directly). Therefore **no** off-curve PDA (`Canonical11 pool sv.authority`) can ever equal `system`; `sv.authority ≠ system` is a mathematical consequence of `Canonical11` once `find_program_address` off-curve exclusion is stated.
   - `SOLANA_INCINERATOR_ID` (`1nc1nerator11111111111111111111111111111111`, base58-decoded 32 bytes `0x05a0b38e...`) is **OFF** the Ed25519 curve (verified directly). Therefore `sv.authority ≠ incinerator` does **not** follow from off-curve membership alone; it is a concrete check on the deployed `(pool, master)` PDA (which can be proved by concrete evaluation on the deployed program/master keys or kept as a named deployment check).
3. **Genesis owner of `sv.authority`**:
   - On a clean deployment (`s0_devnetDeploy`), unallocated accounts start System-owned with 0 bytes, and `AS8I` does not allocate or reassign `sv.authority`. Proving `(postInit sv.authority).copied_owner = system` from `s0_devnetDeploy` + `AS8I` (using narrowed `SPL-R2` + `SPL-R1` / `SignedCopyOwnerAndAccountReadbackRow32`) will simultaneously discharge the strengthened `SafeAuthorityOwner` invariant needed to fix `SPL2-F2`.

---

## 3. Audit of `theoremA5_SPL` and `theoremB6_SPL_*`

**Result: PASS (subject to the `SPL-R2`/`SPL-R4` row repairs and `SPL2-F4` genesis bridge above).**

All programmatic checks in `AuditSpl2Indep.lean` passed:

1. **Direct type visibility of all five proposed SPL rows**:
   - `TheoremA5SplStatement` (`51` binders): `R1=true, R2=true, R3=true, R4=true, R5=true`.
   - `theoremB6_SPL_unified` (`143` binders): `R1=true, R2=true, R3=true, R4=true, R5=true`.
   - `theoremB6_SPL_inMemory` (`133` binders): `R1=true, R2=true, R3=true, R4=true, R5=true`.
   - None of the five proposed rows is hidden inside a bundled structure or helper type; every row appears explicitly in the top-level theorem signature.
   - Minor doc nit (`SPL2-N1`): the docstring on `theoremB6_SPL_unified` (`E2ESplTheoremB6.lean:194-196`) still mentions "four" proposed SPL rows and omits `RootPdaNonSignerRow` (`SPL-R5`), although `RootPdaNonSignerRow` is present as a top-level binder at `E2ESplTheoremB6.lean:374-375`.
2. **Same event structure, same budgets, same 8 conjuncts as native SOL**:
   - `TheoremA5SplStatement` (`E2ESplTheoremA5.lean:456-576`): `8` conjuncts; `lhs5_eq_lhs8 = true` (conjuncts 4, 5, and 8 bound the exact same event `TheoremA3BadSpl`); `rhsUsesExact = true` (conjunct 8 uses `exactSoundCost Q k + epsP2Coll Q_P_tot`, matching native-SOL `TheoremA5Statement`).
   - `theoremB6_SPL_unified` (`E2ESplTheoremB6.lean:198-525`): `8` conjuncts; `lhs4_eq_lhs8 = true` (conjuncts 4, 5, and 8 bound the exact same event `unifiedBadSpl`); `rhsUsesSharp = true` (conjunct 8 uses `b6SharpBound`, matching native-SOL `theoremB6_unified`). `HonestProverAllocSucceeds` is present (`hasAlloc = true` on `B6-SPL`, `hasAlloc = false` on `A5-SPL`); zero `PreprocessFeePayerOwnerRow` (`hasPreFee = false`).
3. **Exact rational bit-security bounds verified independently (`AuditSpl2Indep.probe3_a5_spl_bits`, `probe3_b6_spl_bits`)**:
   - `A5-SPL` at `Q = 2^64, k = 2^20, nPre = 2^19, nCamp = 2^19`:
     - Exact rational value: `8.2427504821... × 10^-13`, giving `log2(Q / bound) = 104.141939... bits` (`104.14 < bits < 104.15`, proved using `3` Init axioms).
   - `B6-SPL` at `releaseBudget`:
     - Exact rational value: `1.69469918943... × 10^-12`, giving `log2(work / bound) = 103.102108... bits` (`103.10 < bits < 103.11`, proved using `3` Init axioms).
4. **`SPL-F3` (`BoundSplPayoutWitness` mint and decimals binding) — CLOSED**:
   - `BoundSplPayoutWitness` (`E2ESplVaultCustody.lean:1830-1895`) explicitly exposes:
     - `vault.is_native_sol_identity_v1 inputs.master.identity = .ok false` (`:1844`)
     - `solana_pubkey.Pubkey.new_from_array inputs.master.identity.asset_mint = .ok sv.mint` (`:1845`)
     - `∃ ms : vault.LegacyMintV1, vault.parse_legacy_mint_v1 (b sv.mint).copied_data.deref = .ok (.Ok ms) ∧ ms.decimals = decimals` (`:1846-1848`)
     - `vault.value_unit_from_decimals decimals = .ok (.Ok unit)` (`:1849`)
     - `payout.amount.val * unit.val` matching the exact physical SPL token debit (`splVaultAmount (b sv.vaultKey) - splVaultAmount (a sv.vaultKey)`).
   - Confirmed independently by `AuditSpl2Indep.probe2_splF3_bound_witness_mint_and_decimals` (3 axioms).

---

## 4. Audit of Non-Vacuity Witnesses

**Result: PASS (with minor nit `SPL2-N1` on `spl_rows_jointly_satisfiable_concrete`, and noting that `ValidSplWithdrawalExecutes` still takes `SplVaultSpecValid` and genesis `SplVaultShape` as conditional hypotheses as in native SOL).**

1. **`nonvacuity_theoremA5_SPL_conditional` (`E2ESplNonVacuity.lean:1058-1386`)** and **`nonvacuity_theoremB6_SPL_conditional` (`E2ESplB6NonVacuity.lean:108-1171`)**:
   - Both instantiate `theoremA5_SPL` and `theoremB6_SPL_inMemory` respectively on a concrete 7-round SPL lifecycle (`nPre = 4, nCamp = 3`):
     - Round 0: 14-account SPL `AS8I` pool + vault initialisation (`cInit`).
     - Round 1: SPL `AS8D` deposit crediting `sv.vaultKey` (`splVaultAmount` strictly increases).
     - Round 2: `AS8C` checkpoint 0.
     - Round 3: proof-buffer upload (`uploadProofsCall`).
     - Round 4: genuine SPL `ASQ8` withdrawal (`cWdr`) executing through the translated Pool (`processTraceAt7S solanaSpec`), committing a nullifier in `committedNullifiersForMaster`, writing an occupied 208-byte marker account (`txWdr_leaves_occupied_208_marker_spl`), and strictly debiting `sv.vaultKey` (`devnetExecRunner_spl_wdr_commits_and_debits`).
     - Round 5: double-spend attempt (`cDbl`) reusing the same nullifier, **proved rejected** (`classify_nullifier_marker_account_v1` rejects the occupied 208-byte marker derived from Round 4; `txDbl.1.committed = false`; `splVaultAmount` unchanged).
     - Round 6: fresh-nullifier forged proof (`cForged`) reaching the verifier CPI and **proved rejected** (`txForged.1.committed = false`; `splVaultAmount` unchanged).
   - The double-spend rejection and forged-proof rejection are **derived** from the translated Pool + verifier code rather than assumed inside `ValidSplWithdrawalExecutes`.
   - `nonvacuity_theoremB6_SPL_conditional` proves positive mass on `H0` under `unifiedSeedMass` (`unifiedSeedMass_H0_pos`), binds `HKDF` idealisation, and returns all three `B6-SPL` bounds (`b5ExactBound`, `b5D4Bound`, `b6SharpBound`).
   - Axiom counts: `89` (`nonvacuity_theoremA5_SPL_conditional`) and `114` (`nonvacuity_theoremB6_SPL_conditional`), zero forbidden axioms.
2. **Unconditional joint satisfiability of `SPL-R1`..`SPL-R5` (`SPL-F4` repair)**:
   - `spl_rows_jointly_satisfiable_unconditional` (`E2ESplNonVacuity.lean:1394-1473`, `17` axioms) fixes `AUDIT-SPL.md` finding `SPL-F4`: its `execute` function returns `.ok (.Ok (st a1.key, st a2.key))` on every in-bounds `(i1, i2)` pair rather than always returning `Err`, so `SPL-R1` is exercised non-vacuously.
   - Nit (`SPL2-N1`): `spl_rows_jointly_satisfiable_concrete` (`E2ESplNonVacuity.lean:1477-1495`) specialises `r = .atom st st`, where `SPL-R5` (`RootPdaNonSignerRow`) reduces to `True`. `AuditSpl2Indep.probe5_new4_spl_rows_joint_sat_nonvacuous_call_root` confirms non-vacuous joint satisfiability on a `.call` root carrying a non-empty `infos` slice `[acc]` with `acc.is_signer = false`, exercising all five rows non-vacuously simultaneously.

---

## 5. Clean Recompilation from Empty Object Directory and `#print axioms` Audit

All eight `E2ESpl` modules plus `AuditSpl2Indep` were recompiled from a verified empty object directory (`OBJ_PRE_COUNT = 0`) against the read-only pinned `0cc6729ce69` + `1b85fbcc301` objects on the Linux build host, one file at a time, inside a cgroup scope capped at `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `TasksMax=256`, using Lean `4.36.0-rc2` (commit `b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a`, binary SHA-256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`) with `-j1 -M7000 -DElab.async=false`.

### 5.1 Module-by-Module Compilation Receipts

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swap | Warns | Source SHA-256 | `.olean` SHA-256 |
|---|---:|---:|---:|---:|---:|---|---|
| `E2ESplRows` | 0 | 5.18 | 5,776,188 | 0 | 0 | `6e992357745f6c3e2230cbe65203a7d5394e2bc11a8feeea351b52621b22cf92` | `d414ff85d321bd5a986717ef58c617c70ee899ca2dcf807d0be63846efb384c0` |
| `E2ESplDispatchExhaustiveness` | 0 | 34.73 | 6,333,868 | 0 | 0 | `d6326baf4d0c78999671388002f766bd220a90a1706dbdbe3e0015a8ef5717d0` | `b4d9e33baa5b532ac7e11c3a245caf91c64029792904d1ce5ae864a8a2b51964` |
| `E2ESplVaultCustody` | 0 | 18.52 | 5,981,840 | 0 | 0 | `e261420e8469ac1af9df274f0b7f8c9a7a7dcfd765145909296af7e65e69d782` | `32b196184ab6c43bdaa45b95489b5719e62a196c1259e8bb165ec6fff0027aad` |
| `E2ESplTheoremA5` | 0 | 3.67 | 5,767,144 | 0 | 0 | `65d0446bfb8d1e566fbcd539543ba54b45545e40fcb7858d7d3e2955829c901c` | `779f20956430e870a9d8ee4ccdf8b707f04b767f81fc0d63509fcd9caa5d4e9a` |
| `E2ESplTheoremB6` | 0 | 10.01 | 6,932,620 | 0 | 0 | `8fea70c24cf4587971018de18edf25cfce81cbd91f319a17bfa58a71b2532976` | `6e460ec34a2dbc4f5bc6f74e30916974f76765b3e2c6de8ec31796eb406c5630` |
| `E2ESplNonVacuity` | 0 | 18.08 | 7,100,796 | 0 | 0 | `e6c10e997fe908cd2432cb121c675be0d77ce49dd715e2d1c15078e58ac11174` | `4612e4c20f864062d7688256a9c36d43b19bfb52164ecf969d2d1b044f5528a0` |
| `E2ESplB6NonVacuity` | 0 | 18.32 | 7,078,588 | 0 | 0 | `2c53852c6fb7a4e75ea65d7218a127b6f05c3805b49312c8c7ae47b9e240b268` | `53fae25fa856d4ff9d417c883678ed116232743bb75ca58fea1b93ee7389d92a` |
| `E2ESplRepairProbes` | 0 | 7.67 | 7,034,784 | 0 | 0 | `3dec865ad37136bd8769054489b91afaa72306a591c41672a79a70389d082195` | `efccf71ccef292519bf4f128269df6a61aa139ff1d5aaaa39807d83052dcf39e` |
| `AuditSpl2Indep` | 0 | 8.34 | 7,074,820 | 0 | 0 | `f9b2ce247e1c7a1aa4769219d87682cf3b91b42fab461d66ee82a020d0f26652` | `e76cf8e4c0ce3b8c31d12185366c5cb5ffef5ab31a139b048b3ec32543066306` |

### 5.2 `#print axioms` and Transitive Closure Summary

| Declaration | Total axioms | Breakdown (`Init` / `Shared` / `X1` / `X2` / `Prover`) | Forbidden | Unexpected module | Closure constants |
|---|---:|---|---:|---:|---:|
| `theoremA5_SPL` | **89** | 3 / 6 / 27 / 53 / 0 | 0 | 0 | 15,411 (`badHits = 0`) |
| `theoremB6_SPL_unified` | **114** | 3 / 6 / 27 / 53 / 25 | 0 | 0 | 30,503 (`badHits = 0`) |
| `theoremB6_SPL_inMemory` | **114** | 3 / 6 / 27 / 53 / 25 | 0 | 0 | 30,528 (`badHits = 0`) |
| `nonvacuity_theoremA5_SPL_conditional` | **89** | 3 / 6 / 27 / 53 / 0 | 0 | 0 | — |
| `nonvacuity_theoremB6_SPL_conditional` | **114** | 3 / 6 / 27 / 53 / 25 | 0 | 0 | — |
| `spl_rows_jointly_satisfiable_unconditional` | **17** | 3 / 0 / 0 / 14 / 0 | 0 | 0 | — |
| `spl_rows_jointly_satisfiable_concrete` | **17** | 3 / 0 / 0 / 14 / 0 | 0 | 0 | — |
| `probe3_a5_spl_bits` / `probe3_b6_spl_bits` | **3** | 3 / 0 / 0 / 0 / 0 | 0 | 0 | — |

Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `SameHashBytes`, `ClaimsBoxOK`, `ProverAllocAvailable`, `FwalletAllocAbort`, `rngCapAllocAbort`, `ValidWithdrawalExecutes`, `ValidSplWithdrawalExecutes`, or any completeness axiom appear in the axiom list or transitive closure of `theoremA5_SPL`, `theoremB6_SPL_unified`, or `theoremB6_SPL_inMemory`.

---

## 6. Exact Repairs Required Before Re-Submission

1. **Fix `SPL2-F1` (`SPL-R2` clause (b))**: Add `(hOk : owner ≠ token ∨ space.val ≠ 355)` to `SystemNonMultisigIx.allocateSeed` (`E2ESplRows.lean:570-571`), correct the docstring at `E2ESplRows.lean:560`, and discharge the new guard in `E2ESplDispatchExhaustiveness.lean` (Pool calls `allocate_with_seed` only with `owner = pool ≠ token` and `space = 208 ≠ 355`).
2. **Fix `SPL2-F3` (`SPL-R2` clause (c))**: Add `(before target).copied_data.deref.val.length = 0` (and/or `ans1 = .Ok ()` in `SplSafeCallLog.allocAssignToken`) to `TokenCpiOwnerWriteRow` clause (c) (`E2ESplRows.lean:668-673`), and discharge it from the Pool `initialize_vault_account` `data_is_empty()` check before `allocate(165); assign(token)`.
3. **Fix `SPL2-F2` (`SPL-R4` + `SplVaultShape`)**: Replace `NotTokenMultisig token (st sv.authority)` inside `SplVaultShape` (`E2ESplRows.lean:138`) with `SafeAuthorityOwner pool token system (st sv.authority)` (`copied_owner = system ∨ copied_owner = pool ∨ (copied_owner = token ∧ data_len ≠ 355)`), or `(st sv.authority).copied_owner = system`, update `SPL-R2` / `SPL-R3` / `SPL-R4` preservation lemmas accordingly, and document the SHA-256 non-collision scope for cross-program PDAs and `create_with_seed` addresses in `SPL-ROWS-PROPOSED.md`.
4. **Fix `SPL2-F4` (Requirement 2)**: Prove from the pinned `AspisX2` Pool `AS8I` code (`initialize_vault_account` + `require_initialized_empty_vault_copy_v1`) and `SourceStartClean` that a committed SPL `AS8I` initialisation establishes `Initial11`, `Canonical11`, and the genesis authority invariant (plus `sv.authority ≠ system` from off-curve membership; leaving `sv.authority ≠ incinerator` either checked concretely on the deployed `(pool, master)` PDA or explicitly labelled as a concrete deployment check).
5. **Fix `SPL2-N1`**: Update the docstring at `E2ESplTheoremB6.lean:194-196` from "four" to "five" proposed rows (listing `RootPdaNonSignerRow`), and upgrade `spl_rows_jointly_satisfiable_concrete` to use a `.call` root with non-empty `infos` (as in `AuditSpl2Indep.probe5_new4_spl_rows_joint_sat_nonvacuous_call_root`).
