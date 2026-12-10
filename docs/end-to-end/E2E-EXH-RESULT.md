Proved (compiled and sealed against the 9 Dec 2026 pin `origin/main` `f8885630f3c`, Rust `61f7a4126a5`, `AspisX2/Funs.lean` sha256 `b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708`, `AspisX1/Funs.lean` `a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a`, QUICK prover, wasm32 page; 4 new/repaired sealed `.olean`s in `OFFLOADS/codex-e2e-exh-20261209-r5/objects` on top of read-only `OFFLOADS/codex-e2e-exh-20261209-r4/objects` and `OFFLOADS/pnland-ed79a5b0bb9/stage/objects`, **94** audited theorems, 0 `sorryAx`/0 `native_decide`/0 new axioms): (1) **Round 5 Finding 4 & Repair**: attempting the real `AS8D` deposit witness revealed an over-quantification bug in Round 4's `UnsignedCopyTwoVaultReadback` (quantifying over arbitrary 3-account `infos` slices conflicts with adopted `PoolCpiOwnerWriteRow` whenever Solana `program::invoke` accepts the permuted slice `[vault, source, system]`, proved unsatisfiable in `round4_unconstrained_readback_unsatisfiable`, `E2ENativeDepositNonVacuity.lean:734`); repaired `UnsignedCopyTwoVaultReadback` (`E2ERuntimeFaithfulVaultEffect.lean:215-261`) pins `rent` to `env.rent` and `infos` to `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts`; (2) **Round 5 Real `AS8D` Native Deposit Non-Vacuity (RELATIVE TO the listed SDK rows and `NOT-A-ROW` premises in §4.2)**: `faithfulPoolVaultBundle_nonvacuous_deposit6` (`:855`), `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6` (`:1439`, `ts = [t]`, `k = 1, Q = 0`, all oracles `H`), and `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` (`:1624`) discharge repaired `UnsignedCopyTwoVaultReadback` and the full `FaithfulPoolVaultBundle` + join premise set **NON-VACUOUSLY** on a real 6-account `AS8D` native deposit (`load_deposit_inputs_v1 = .ok (.Ok inputs)`, `is_native_sol_identity_v1 = .ok true`, `dep = 2, wit = 0`, `vault 890_880 → 2_890_880`, `source 10_005_000 → 10_000_000 → 8_000_000`); (3) **Rounds 1–4**: R4 (`RuntimePoolVaultEffect`) derived as a theorem (`runtimePoolVaultEffect33_of_faithful33`, `E2ERuntimeFaithfulVaultEffect.lean:3587`) from adopted `AspisContracts.RuntimeFaithfulPool33` (`PoolInvocationEnv7.lean:457`, adopted 9 Dec 2026 WITH CONDITIONS discharged by `processTraceAt7_logged_writes_and_transfers_ok` at `:2027`), R3 completely removed in `native_debits_backed_unaided_exhausted_faithful_multiIx` (`E2ENativeFaithfulJoin.lean:1037`, bound `((Q : ℚ) + (k : ℚ)) / 2^100`) and `_with_kappa` (`:1098`, bound `+ kappa (Q + 1111 * k)`), and 15-account real withdrawal non-vacuity (`:1173`, `wit = 2`, `vault 5_890_880 → 3_890_880`) all re-verified against the repaired readback in `r5`. **What is assumed about the runtime (plain words)**: (R1) aborted tx rolls back `vaultKey` (`RuntimeAtomic6`); (R2) committed non-Pool ix cannot debit, mutate data, or change owner of a non-zero Pool vault PDA (`nativeVaultOutsideRuleV2`); (Preprocessing/Threading) tx preprocessing preserves `vaultKey` (`RUNTIME_CUSTODY21.preprocess13`) and top-level instructions thread sequentially (`Thread21`); (Faithfulness — replacing R4) on each top-level Pool invocation, accounts afterwards equal the in-order fold `effect32` of logged CPIs, data writes, and direct lamport transfers (`RuntimeFaithfulPool33`, adopted 9 Dec 2026 with conditions), plus adopted CPI/write/lamport frame, owner, and SDK rows and the 3 non-`RuntimeFaithfulPool33` facts (`ClusterRentMinAt`, `PoolLamportsCarried`, repaired `UnsignedCopyTwoVaultReadback` — noting zero-debit deposit preservation holds WITHOUT any readback row via `faithful33_deposit_nondebiting_without_readback`); (R5) on a committed `ASQ8` call, the Pool→Verifier CPI invokes `AspisX1`'s `Stage2.entry (Stage2.finish (dig H))` on Pool-encoded request bytes matching some submission `r ∈ runs` (M-F1-1 + single-oracle alignment); plus 2 verifier stdlib rows (`ContractAny`, `ContractReserve`). **Adopted 9 Dec 2026** (owner, about 19:45 GMT; see the adoption record below): the 3 non-`RuntimeFaithfulPool33` facts `ClusterRentMinAt`, `PoolLamportsCarried` and repaired `UnsignedCopyTwoVaultReadback` are now runtime rows. **Still missing**: concrete byte-level `AS8D`/`ASQ8` + `AspisX1` proofs discharging `NOT-A-ROW` opaque Solana syscalls; SPL (`TxClassFee58`) exhaustiveness; M-F1-5 (nullifier uniqueness — same note can still back two debits) and M-F1-6 (anchor-root authenticity — a debit can still be proved against a root that was never the Pool's); honest-user/redirect (F2), privacy (F3), completeness (F4). Does NOT conclude "funds are safe", "no theft", or "no double spend".
TARGET: pin of 9 December 2026 = origin main f8885630f3c (Rust 61f7a4126a5); pool translation AspisX2/Funs.lean sha256 b4cfd4762703045fa87e7a599f5e67f73cd4bfb34f28f9569c06101c58b79708, verifier AspisX1/Funs.lean a29cb39935ac1d924d61aab55d402cee03851bb18dd975d4d6315f836d0bc14a; prover build QUICK only; wasm32 page.

# M-F1-9 (Class Exhaustiveness): Final Report (Round 5 Compiled & Sealed)

## Adoption record, 9 December 2026

The owner adopted three runtime rows on 9 December 2026 at about 19:45 GMT. The decision was taken in zk-ed's session ("Adopt" on each of the three) and relayed to zk-de by zk-ed. The adopted texts are the definitions at archive `wip/e2e-exh` `c0350b35ab6`:

| Row | Adopted text | Wording put to the owner |
|---|---|---|
| `ClusterRentMinAt` | `proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:266-269` | The cluster's rent-exempt minimum for an empty account is at least `rentMin`. |
| `PoolLamportsCarried` | `proofs/sequence-invariants/PoolNativeLamportBounds32.lean:30-33` | `AccountInfo::lamports()` returns the lamports held. |
| `UnsignedCopyTwoVaultReadback` (repaired text) | `proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-262` | After a native deposit's System transfer, the vault account Solana holds equals the copy the transfer call returned, for that deposit's own accounts and rent only. |

Notes on the record:

- The repaired `UnsignedCopyTwoVaultReadback` is the adopted one. It fixes `env.rent`, the `token_start .. token_start + 3` account slice and the output of `vault.exact_native_deposit_transfer_account_infos_v1`. The round-4 text is discarded: it is unsatisfiable (`round4_unconstrained_readback_unsatisfiable`, `E2ENativeDepositNonVacuity.lean:734`).
- `ClusterRentMinAt` sits at line 266 in `c0350b35ab6`. It was at line 249 in round 4 (`019174f4bbc`); the text is the same in both.
- The three rows are assumptions about the Solana runtime and SDK. Nothing proves them. The repaired readback row and the other two are met together on a real native deposit by `faithfulPoolVaultBundle_nonvacuous_deposit6` (`E2ENativeDepositNonVacuity.lean:855`), relative to the premises listed in §4.2.
- Nothing else changes. The `NOT-A-ROW` success premises on opaque SDK calls in §4 stay open.
- Sections 1 to 4 below were written before the adoption and still call these three facts "missing" or "not yet adopted"; read them with this record. The docstrings in the Lean sources carry the same older wording. They change at the next compile of these modules, so that the sealed objects and their receipts keep matching the source they were built from.

## 0. Round 5 (Item 1): Finding 4 Counterexample, Readback Repair, and Non-Vacuous Real `AS8D` Native Deposit Witness

### 0.1 Finding 4 — Over-Quantification Bug Caught in Round 4's `UnsignedCopyTwoVaultReadback`

- Attempting to discharge `UnsignedCopyTwoVaultReadback` non-vacuously on a real `AS8D` native deposit revealed that Round 4's definition (`E2ERuntimeFaithfulVaultEffect.lean:208-245` in `r4`, preserved verbatim as `UnsignedCopyTwoVaultReadback_Round4` in `E2ENativeDepositNonVacuity.lean:688`) quantified universally over ALL `infos : Array AccountInfo 3#usize` without tying `infos` to `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts` (and without tying `rent` to `env.rent`).
- On real Solana (`account_write.rs:113-143`), `solana_program::program::invoke` matches accounts in `account_infos` by **pubkey**, not slice index: calling `invoke_copy_two_v1(transferIx, &[vault, source, system], 0, 1)` succeeds and copies `source` (owner = `system_program::id() ≠ program_id`) as the 2nd output `vault_after`. Round 4's unconstrained `UnsignedCopyTwoVaultReadback` then contradicts adopted `PoolCpiOwnerWriteRow` (which requires owner `program_id`). Round 4 missed this because its `ASQ8` withdrawal witness discharged `UnsignedCopyTwoVaultReadback` vacuously via the `ASQ8 ≠ AS8D` magic mismatch.
- **Machine-checked counterexample**: `AspisE2E.DepositNonVacuity.round4_unconstrained_readback_unsatisfiable` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:734`).
- **Repair**: `UnsignedCopyTwoVaultReadback` (`proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:215-261`) now takes `env : InvocationSyscalls7` and adds the 3 forward-run pinning premises already in scope in `faithful33_deposit_sync` (`:2268`):
  1. `env.rent = .ok (.Ok rent)`,
  2. `Slice.index accounts { start := token_start, end := wrapping_add token_start 3#usize } = .ok native_accounts`,
  3. `vault.exact_native_deposit_transfer_account_infos_v1 native_accounts = .ok (.Ok infos, back)`.

### 0.2 Non-Vacuous Real 6-Account `AS8D` Native Deposit Witness (`ts = [t]`)

- Concrete 6-account same-page native SOL deposit (`Entry6 a`, `FOREST_NATIVE_DEPOSIT_SAME_PAGE_ACCOUNT_COUNT = 6#usize`): `a 0 = master`, `a 1 = lane`, `a 2 = current_page` (`ExistingSamePage`), `a 3 = depositor/source` (`10_005_000` pre-tx → `10_000_000` at entry → `8_000_000` post-deposit), `a 4 = native_vault` (`890_880` → `2_890_880`), `a 5 = system_program`, `inputs.amount = 2#u32` (`2_000_000` lamports = `2 * NATIVE_SOL_UNIT`).
- **Discharged non-vacuously** (no magic contradiction; `load_deposit_inputs_v1` returns `.ok (.Ok inputs)` and `is_native_sol_identity_v1 = .ok true`, with concrete `uDeposit` moving `2_000_000` lamports from `a 3` to `a 4` while obeying `poolInvokeUnsignedFrame`, `PoolCpiOwnerWriteRow`, and repaired `UnsignedCopyTwoVaultReadback`):
  - `faithfulPoolVaultBundle_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:855`),
  - `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6` (`:1439`, whole-premise non-vacuity of the R3-free, R4-derived headline join at `ts H = [tx_deposit]`, `k = 1`, `Q = 0`, for ALL oracles `H`, hitting exact `VaultProjectedNativeTxClass.nativeDeposit` at `dep = 2, wit = 0`),
  - `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` (`:1624`, whole-premise non-vacuity of the 1-to-1 single-step replacement `native_debits_backed_unaided_exhausted_faithful` at `ts H = [tx_deposit]`, `k = 1`, `Q = 0`).
- **Status**: **non-vacuous RELATIVE TO the listed SDK rows** (and flagged `NOT-A-ROW` opaque premises in Section 4.2 below).

## 1. Summary of Round 4 Deliverables (Compiled & Verified)

### 1.1 Deriving R4 (`RuntimePoolVaultEffect`) from Adopted `AspisContracts.RuntimeFaithfulPool33`

- **Imported `ds-inv` closure (`archive/codex/ds-inv-20261208`, commit `7f7ddd1594d`)**: checked out the exact 4 minimal files not already on `main` (`proofs/sequence-invariants/{PoolCombinedNative32.lean, PoolDispatchAndInit6.lean, PoolInvocationEnv7.lean, PoolNativeLamportBounds32.lean}`), with mechanical 9-Dec-pin rebase where `AspisX2` renamed helper locals/wrappers (0 edits to any file already on `main`), plus `proofs/end-to-end/E2EForeignPoolCpis.lean` extracting `ForeignPoolLog` and `{initialize,checkpoint,deposit}_cpis_foreign` verbatim from `PoolDoubleSpendPreserve58.lean:761-1744` without any `TxClassFee58` dependency.
- **Owner adoption record & conditions (`PoolInvocationEnv7.lean:444-465`, `archive/codex/ds-inv-20261208:docs/sequence-invariants/DS-RESULT.md:8-22`, adopted 9 Dec 2026 WITH CONDITIONS, discharged in `gm-dsinv8`)**:
  > `RuntimeFaithfulPool33` (adopted 9 Dec 2026 with conditions): for a successful top-level Pool invocation, on which every logged write and lamport transfer answered `Ok` (lemma `AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok`, `PoolInvocationEnv7.lean:2027`), the accounts afterwards equal the in-order fold (`effect32`) of the logged CPIs, data writes and direct lamport transfers from the accounts before; nothing else changes any account. The non-vacuity theorems show the hypotheses are consistent; that real Solana satisfies this row is what the adoption asserts.
  - **Condition 1 (Ok lemma)**: `AspisRefine.Pool.InvocationEnv7.processTraceAt7_logged_writes_and_transfers_ok` (`PoolInvocationEnv7.lean:2027`) compiled and axiom-audited (`E2EExhAudit.lean`) in `r4` — guarantees every logged `.WRITE` and `.TRANSFER_LAMPORTS` entry in `processTraceAt7` returned `.ok (.Ok ())`.
  - **Condition 2 (Log-completeness gate)**: `tools/dsinv/check_log_completeness.sh` passed in `gm-dsinv8` (0 unlogged `write_account_data_v1`, `transfer_lamports_v1`, raw write helper, or `process_pair_forest_*` calls in logged-trace definitions).
- **Field-by-field derivation of R4 (`runtimePoolVaultEffect33_of_faithful33`, `proofs/end-to-end/E2ERuntimeFaithfulVaultEffect.lean:3570`)**:

| Round 3 R4 Field | Round 4 Derivation Status | Proved Theorem / Exact Missing Fact |
|---|---|---|
| `hRow` | Already-adopted row | `AspisContracts.AccountWriteBoundary.transferLamportsPoolFnV2` (`NativeSolRuntimeBoundaryV2.lean:86`). |
| `hWithdrawSync` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_withdraw_sync` (`E2ERuntimeFaithfulVaultEffect.lean:1452`): projects `fold32` over `run32_stages` onto `vaultKey` using `prepare_cpis_foreign`, `verify_cpis_foreign`, `terminalWrites32_preserves_vault`, and `settleTrace32_native_inv`. |
| `hTransferFeeSync` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_transfer_fee_sync` (`E2ERuntimeFaithfulVaultEffect.lean:1595`): same projection for private transfer with native fee (`feeTrace32_native_inv`). |
| `hWithdrawFeeSync` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_withdraw_fee_sync` (`E2ERuntimeFaithfulVaultEffect.lean:1742`): projects both native transfers in order (`post v p f (post v d w pre) vaultKey`); Finding 3.3 alias-overflow guard `destAcc.key = payAcc.key → ...` is **VACUOUSLY DISCHARGED (`False.elim`)** by `unique_accounts_disjoint` (since `plan_pair_forest_spend_layout_v1` enforces pairwise-distinct keys). |
| `hDisjointPreserves` | **PROVED from `RuntimeFaithfulPool33`** | `faithful33_disjoint_nondebiting` (`:3301`) proves `NonDebitingVaultTransition` (`NativeVaultShape` preserved ∧ `pre.lamports ≤ post.lamports`, sufficient for `(dep = 0, wit = 0)` solvency!) across all 8 `PoolVaultDisjointCall` cases (`initNativePostInit`, `initSpl`, `checkpoint`, `depositSpl`, `depositOtherNativeVault`, `terminalSpl`, `terminalNoFeeTransfer`, `terminalOtherNativeVault`), using `E2EForeignPoolCpis.{initialize,checkpoint,deposit}_cpis_foreign`, `{initialize,checkpoint,deposit}Trace_writes_ne_vault`, adopted `PoolCpiOwnerWriteRow` (`CandidateRuntimePoolOwnerWrite`, adopted 8 Dec), and `poolFrame12`. Exact equality `root.post vaultKey = root.pre vaultKey` is ALSO proved for `terminalNoFeeTransfer` and `terminalOtherNativeVault` (`faithful33_disjoint_terminal_exact`, `:3067`). |
| `hDepositSync` | **Zero-debit PROVED without readback; exact `vault_after` needs Missing Fact #1** | Without any copy-two readback row, `faithful33_deposit_nondebiting_without_readback` (`:1930`) ALREADY proves `NonDebitingVaultTransition` (zero debit). To recover exact credit `root.post vaultKey = vault_after` (`dep = inputs.amount`, `faithful33_deposit_sync`, `:1961`), the **EXACT MISSING FACT #1 (`NOT-YET-ADOPTED` in `contracts/`)** is `UnsignedCopyTwoVaultReadback` (`E2ERuntimeFaithfulVaultEffect.lean:208`): unsigned 2-account CPI read-back counterpart of adopted `RuntimeCpi_S2TrustedSdkBorrow.copyOneStateAt` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_copyOneStateAt.lean:11`), stating that after `invoke_copy_two_v1` returns `.Ok (src_after, vault_after)`, the folded state at `vaultKey` equals `vault_after`. |
| `hBeforeSync` | **Does NOT follow from `RuntimeFaithfulPool33` alone; PROVED from `EntryLamports` + Missing Fact #2** | `faithful33_before_sync` (`:327`) proves `(root.pre acc.key).copied_lamports = lam` in 2 lines from adopted `AspisContracts.EntryLamports` (`contracts/EntryLamports.lean:11`) + **EXACT MISSING FACT #2 (`NOT-A-ROW` standalone file in `contracts/`)**: `PoolLamportsCarried` (`PoolNativeLamportBounds32.lean:30`, connecting `AccountInfo.impl.lamports acc = .ok lam` to `cellLamports acc.lamports = lam`). |
| `hRentEq` | **Does NOT follow from `RuntimeFaithfulPool33`** | **EXACT MISSING FACT #3 (`NOT-A-ROW` in `contracts/`)**: `ClusterRentMinAt` (`E2ERuntimeFaithfulVaultEffect.lean:249`: `Rent::get = .ok (.Ok rent) → ∃ rU64, Rent::minimum_balance rent 0 = .ok rU64 ∧ rentMin ≤ rU64.val`). |

### 1.2 Removing R3 ("At Most One Vault-Touching Top-Level Instruction per Transaction")

- **R3 IS REMOVED**: `native_debits_backed_unaided_exhausted_faithful_multiIx` (`proofs/end-to-end/E2ENativeFaithfulJoin.lean:1037`) and `native_debits_backed_unaided_exhausted_faithful_multiIx_with_kappa` (`:1098`) lift BOTH deterministic Native SOL vault conservation AND verifier debit-backing soundness over each committed transaction's ordered list of top-level instructions `t.1.instructions : List Execution21` (`Thread21`), allowing arbitrarily many vault-touching top-level instructions per transaction (e.g., System donations + multiple Pool calls in one tx) with the exact same bounds `((Q : ℚ) + (k : ℚ)) / 2^100` and `+ kappa (Q + k * 1111)`.
- The direct 1-to-1 single-step replacements `native_debits_backed_unaided_exhausted_faithful` (`:576`) and `_with_kappa` (`:655`) are also proved for exact BEFORE/AFTER comparison against Round 3.

---

## 2. Verbatim BEFORE / AFTER Statements (`file:line`)

### 2.1 BEFORE — Original Class-Hypothesis Join (`proofs/end-to-end/E2ENativeDebitsJoin.lean:1145-1169`)

```lean
theorem native_debits_backed_unaided
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (dc : DataCells) (lc : LamportCells)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (deltas : (Bytes → State) → List (Nat × Nat))
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hAligned : ∀ H, NativeCampaignAligned dc lc H program_id vaultKey rentMin
      (ts H) (deltas H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    (∀ H,
      NativeVaultShape program_id (after H vaultKey) ∧
      rentMin ≤ (after H vaultKey).copied_lamports.val ∧
      NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
    e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
      ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

### 2.2 BEFORE (Round 3) — Assumed R4 & Single-Step R3 (`proofs/end-to-end/E2ENativeExhaustedJoin.lean:1408-1435`)

```lean
theorem native_debits_backed_unaided_exhausted
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, RuntimeCampaignModel H program_id vaultKey rentMin
      (ts H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H, (deltas H).length = (ts H).length ∧
        List.Forall₂ (fun td r =>
          VaultProjectedOracleNativeTxClass H program_id vaultKey rentMin
            td.1 td.2.1 td.2.2 r.context) ((ts H).zip (deltas H)) (campaignRuns D d adv k H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

### 2.3 AFTER (Round 4, Direct 1-to-1 Replacement: R4 Replaced by `RuntimeFaithfulPool33`) (`proofs/end-to-end/E2ENativeFaithfulJoin.lean:576-604`, `_with_kappa` at `:655-683`)

```lean
theorem native_debits_backed_unaided_exhausted_faithful
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, RuntimeFaithfulCampaignModel H program_id vaultKey rentMin
      (ts H) (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ deltas : (Bytes → State) → List (Nat × Nat),
      (∀ H, (deltas H).length = (ts H).length ∧
        List.Forall₂ (fun td r =>
          VaultProjectedOracleNativeTxClass33 H program_id vaultKey rentMin
            td.1 td.2.1 td.2.2 r.context) ((ts H).zip (deltas H)) (campaignRuns D d adv k H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey (deltas H) (before H) (after H)) ∧
      e2eNativeDebitsFailureMass D d program_id vaultKey rentMin adv k deltas before after g ≤
        ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

### 2.4 AFTER (Round 4 Headline: BOTH R4 Derived from `RuntimeFaithfulPool33` AND R3 Removed!) (`proofs/end-to-end/E2ENativeFaithfulJoin.lean:1037-1065`, `_with_kappa` at `:1098-1127`)

```lean
theorem native_debits_backed_unaided_exhausted_faithful_multiIx
    (D : LiteralByteProtocol.Decoder) (d : Input)
    (ContractAny : AspisContracts.CoreIteratorAny.chunksExactU8)
    (ContractReserve : AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact)
    (program_id vaultKey : solana_pubkey.Pubkey) (rentMin : Nat)
    (hRentPos : 0 < rentMin)
    (adv : Adversary Bytes State EntryContext) (k Q : Nat) (hk : 1 ≤ k)
    (budget : ∀ (H : Bytes → State) (V : EntryContext → Program Bytes State Bool),
      ownReads V id adv H k [] [] ≤ Q)
    (ts : (Bytes → State) → List ObservedTransaction13)
    (before after : (Bytes → State) → AspisX2.PhysicalAccountState)
    (hInitShape : ∀ H, NativeVaultShape program_id (before H vaultKey))
    (hInitRent : ∀ H, rentMin ≤ (before H vaultKey).copied_lamports.val)
    (hThread : ∀ H, Transactions13 (ts H) (before H) (after H))
    (hRuntime : ∀ H, ∀ t ∈ ts H,
      RuntimeMultiIxFaithfulTxModel H program_id vaultKey rentMin t (campaignRuns D d adv k H))
    (g : Bytes → State) :
    ∃ txIxDeltas : (Bytes → State) → List (List (Nat × Nat)),
      (∀ H, List.Forall₂ (fun t ixDs =>
        VaultProjectedMultiIxOracleTxClass33 H program_id vaultKey rentMin
          t ixDs (campaignRuns D d adv k H)) (ts H) (txIxDeltas H)) ∧
      (∀ H,
        NativeVaultShape program_id (after H vaultKey) ∧
        rentMin ≤ (after H vaultKey).copied_lamports.val ∧
        NativeAdditiveSolvencyConclusion vaultKey
          ((txIxDeltas H).map fun ds => (sumDeposited ds, sumWithdrawn ds)) (before H) (after H) ∧
        NativeAdditiveSolvencyConclusion vaultKey (txIxDeltas H).flatten (before H) (after H)) ∧
      e2eNativeMultiIxDebitsFailureMass D d program_id vaultKey rentMin adv k
        txIxDeltas before after g ≤ ((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100
```

Unabsorbed variant `native_debits_backed_unaided_exhausted_faithful_multiIx_with_kappa` (`E2ENativeFaithfulJoin.lean:1098-1127`): identical hypotheses and deterministic conclusion, with failure mass bound `((Q : ℚ) + (k : ℚ)) / (2 : ℚ) ^ 100 + BinCombinedMerkleCollision.kappa (Q + k * 1111)`.

### 2.5 Key Supporting Theorems Proved (`file:line`)

| Theorem | Location | What It Proves |
|---|---|---|
| `processTraceAt7_logged_writes_and_transfers_ok` | `PoolInvocationEnv7.lean:2027` | Condition 1 Ok lemma for adopted `RuntimeFaithfulPool33` (rebased & audited in `r4`). |
| `{initialize,checkpoint,deposit}_cpis_foreign` | `E2EForeignPoolCpis.lean:960,481,430` | Every logged CPI in `initialize`, `checkpoint`, `deposit` targets a foreign program (`≠ pool`), with zero verifier CPIs. |
| `faithful33_before_sync` | `E2ERuntimeFaithfulVaultEffect.lean:327` | Derives `hBeforeSync` from adopted `EntryLamports` + `PoolLamportsCarried`. |
| `faithful33_{withdraw,transfer_fee,withdraw_fee}_sync` | `E2ERuntimeFaithfulVaultEffect.lean:1452,1595,1742` | Derives `hWithdrawSync`, `hTransferFeeSync`, `hWithdrawFeeSync` (with vacuous alias guard) directly from `RuntimeFaithfulPool33`. |
| `faithful33_deposit_nondebiting_without_readback` / `faithful33_deposit_sync` | `E2ERuntimeFaithfulVaultEffect.lean:1930,1961` | Zero-debit preservation on `AS8D` WITHOUT any readback row; exact `vault_after` credit with `UnsignedCopyTwoVaultReadback`. |
| `faithful33_disjoint_terminal_exact` / `faithful33_disjoint_nondebiting` | `E2ERuntimeFaithfulVaultEffect.lean:3067,3301` | Exact preservation on disjoint terminal calls; `NonDebitingVaultTransition` on all 8 `PoolVaultDisjointCall` cases from `RuntimeFaithfulPool33`. |
| `runtimePoolVaultEffect33_of_faithful33` | `E2ERuntimeFaithfulVaultEffect.lean:3570` | Master R4-as-a-theorem derivation from `FaithfulPoolVaultBundle` (`RuntimeFaithfulPool33`). |
| `pool_call_{exhaustiveness,oracle_exhaustiveness}_from_faithful33` | `E2ENativeFaithfulJoin.lean:199,269` | Per-invocation Pool-call exhaustiveness directly from `RuntimeFaithfulPool33` (no R4). |
| `native_debits_backed_unaided_exhausted_faithful` / `_with_kappa` | `E2ENativeFaithfulJoin.lean:576,655` | Direct 1-to-1 single-step replacement with R4 replaced by `RuntimeFaithfulPool33`. |
| `native_debits_backed_unaided_exhausted_faithful_multiIx` / `_with_kappa` | `E2ENativeFaithfulJoin.lean:1037,1098` | R3-free, R4-derived headline join over multi-instruction transactions. |
| `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15` | `E2ENativeFaithfulJoin.lean:1173` | Whole-premise 15-account withdrawal non-vacuity **RELATIVE TO the listed SDK rows** (§4.1), hitting committed withdrawal `wit = 2` at `H0`. |
| `round4_unconstrained_readback_unsatisfiable` | `E2ENativeDepositNonVacuity.lean:734` | **Round 5 Finding 4**: proves Round 4's unconstrained `UnsignedCopyTwoVaultReadback` is inconsistent with `PoolCpiOwnerWriteRow` on permuted `[vault, source, system]`. |
| `faithfulPoolVaultBundle_nonvacuous_deposit6` | `E2ENativeDepositNonVacuity.lean:855` | **Round 5**: non-vacuous `FaithfulPoolVaultBundle` on a real 6-account `AS8D` native deposit (`load_deposit_inputs_v1 = .ok (.Ok inputs)`, `dep = 2`, `vault 890_880 → 2_890_880`, `source 10_000_000 → 8_000_000`). |
| `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6` | `E2ENativeDepositNonVacuity.lean:1439` | **Round 5 Headline**: whole-premise non-vacuity of the R3-free, R4-derived join on a real `AS8D` native deposit (`ts = [t]`, `k = 1, Q = 0`, all `H`, exact `(2, 0)` deposit class), **RELATIVE TO the listed SDK rows** (§4.2). |
| `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` | `E2ENativeDepositNonVacuity.lean:1624` | **Round 5**: whole-premise non-vacuity of the single-step faithful join on the same real `AS8D` native deposit (`ts = [t]`, `k = 1, Q = 0`). |
| Rounds 1–3 theorems (`nativeObserved_withdraw_hAfter_unsatisfiable`, `process_instruction_native_vault_exhaustive`, `runtime_tx_model_nativeWithdraw_nonvacuous_real15`, `native_debits_backed_unaided_exhausted_nonvacuous_real15`, `multiIx_sequence_solvency_additive`, `multiIx_two_vault_ops_in_one_tx_nonvacuous`) | `E2ENativeCounterexample.lean`, `E2ENativeDispatchExhaustiveness.lean`, `E2ENativeExhaustedJoin.lean`, `E2ENativeWithdrawNonVacuity.lean`, `E2ENativeMultiIxSolvency.lean` | All preserved, sealed in `r4`, and re-audited in `r5`. |

---

## 3. Hypotheses by Class (`native_debits_backed_unaided_exhausted_faithful_multiIx`)

1. **Adopted runtime & SDK rows**:
   - **Whole-entrypoint Pool faithfulness (replaces R4)**: `AspisContracts.RuntimeFaithfulPool33` (`PoolInvocationEnv7.lean:457`, adopted 9 Dec 2026 WITH CONDITIONS discharged by `processTraceAt7_logged_writes_and_transfers_ok` at `:2027`).
   - **Adopted companion runtime/CPI/write/lamport rows**: `AccountWriteBoundary.transferLamportsPoolFnV2` (`NativeSolRuntimeBoundaryV2.lean:86`), `AccountWriteBoundary.poolFrame12` (`AspisVaultPoolEffects12.lean:45`), `PoolCpiOwnerWriteRow` (= `CandidateRuntimePoolOwnerWrite`, adopted 8 Dec), `EntryData` (`contracts/EntryData.lean:11`), `EntryLamports` (`contracts/EntryLamports.lean:11`), `RuntimeCpi.{poolInvokeUnsignedFrame, poolInvokeSignedFrame, poolInvokeFrame}` (`contracts/RuntimeCpi_poolInvoke*Frame.lean`), `RuntimeCpi_S2TrustedSdkBorrow.{invokeSignedCopyOne, copyOneFrame}` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15,28`), `RuntimeCpi_RuntimeReturnData.invokeForReturnData` (`contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean:23`), `RuntimeAtomic6` (`R1`), `nativeVaultOutsideRuleV2` (`R2`), `RUNTIME_CUSTODY21.preprocess13` (`hPreprocess`), `Thread21` (`hThread`).
   - **Adopted Pool & Verifier SDK rows**: `CoreIteratorAny.chunksExactU8` (`ContractAny`), `AllocatorABICompilerSourceToELF.tryReserveExact` (`ContractReserve`), `SdkTypeModels.poolPubkeyEq`, `S2TrustedSdkBorrow.{poolAccountInfoClone, PoolBorrowCarried}`, `SdkInstructionBuilders.{poolAccountMeta, createWithSeedWritable, allocateWithSeedWritable, assignWithSeedWritable, transferWritable}`, `SystemBuilders12` (7 `SdkInstructionBuilders.pool*` + `SdkConstant.poolSystemTokenDistinct`). (`VecIsEmptyContract` is proved unconditionally via `vecEmpty_of_stdlib`.)
2. **Non-`RuntimeFaithfulPool33` runtime facts isolated as explicit premises (3 total, NOT yet standalone files under `contracts/`)**:
   - **Missing Fact #1**: `UnsignedCopyTwoVaultReadback` (`E2ERuntimeFaithfulVaultEffect.lean:208`, only needed for exact `AS8D` credit accounting `dep = inputs.amount`; NOT needed for zero-debit preservation `faithful33_deposit_nondebiting_without_readback`).
   - **Missing Fact #2**: `PoolLamportsCarried` (`PoolNativeLamportBounds32.lean:30`, `AccountInfo.impl.lamports` ↔ `cellLamports`).
   - **Missing Fact #3**: `ClusterRentMinAt` (`E2ERuntimeFaithfulVaultEffect.lean:249`, `Rent::minimum_balance rent 0 ≥ rentMin`).
3. **Cross-program CPI & oracle alignment (`R5`)**: on a committed `ASQ8` call, the Pool→Verifier CPI invokes `AspisX1`'s `Stage2.entry (Stage2.finish (dig H))` on the Pool-encoded request bytes matching some submission `r ∈ campaignRuns D d adv k H` (`M-F1-1` + single-oracle alignment).
4. **Deployment distinctness**: `program_id ≠ system`, `program_id ≠ token`, `system_program.id = .ok system`, `LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token`, `EntryOwner8`.
5. **Facts about our own code taken as given**: **None** (Pool-encoder to Verifier-decoder agreement is proved via `E2ERequestCodecBridge.pool_encode_verifier_decode_eq`; Pool dispatch exhaustiveness is proved directly over `AspisX2.processor.process_instruction`; R4 is proved from `RuntimeFaithfulPool33`).
6. **Scope conditions**: unaided adversary (`adv : Adversary Bytes State EntryContext`, no honest-prover oracle / honest traffic; redirect is F2); `1 ≤ k`, `ownReads ≤ Q`; `0 < rentMin`, initialized Native SOL vault (`hInitShape`, `hInitRent`), sequential threading `Transactions13` (`hThread`). **Single-Pool-vault-step restriction R3 is REMOVED.**

---

## 4. Audit of Opaque SDK / Runtime Hypotheses in Non-Vacuity Theorems (`ADOPTED ROW` vs `NOT-A-ROW`)

### 4.1 15-Account Real Withdrawal (`ASQ8`) Non-Vacuity Theorems (Rounds 3–4)

All three 15-account real-shaped withdrawal non-vacuity theorems —
- **(A)** `runtime_tx_model_nativeWithdraw_nonvacuous_real15` (`proofs/end-to-end/E2ENativeWithdrawNonVacuity.lean:764`),
- **(B)** `native_debits_backed_unaided_exhausted_nonvacuous_real15` (`proofs/end-to-end/E2ENativeWithdrawNonVacuity.lean:1083`), and
- **(C)** `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_real15` (`proofs/end-to-end/E2ENativeFaithfulJoin.lean:1173`)

— are **non-vacuous RELATIVE TO the listed SDK rows** (and the explicitly flagged `NOT-A-ROW` opaque-evaluation premises below). Every single opaque SDK/runtime hypothesis of (A), (B), and (C) is listed below:

| Parameter | Opaque SDK / Runtime Call(s) | In | Status & Adopted Row (`name`, `file:line`, concrete args) or `NOT-A-ROW` | Why the Deployed Program / Runtime Meets It |
|---|---|---|---|---|
| `ContractAny` | `AspisX1.core.iter.traits.iterator.Iterator.any.default` | B, C | **ADOPTED ROW**: `AspisContracts.CoreIteratorAny.chunksExactU8` (`contracts/CoreIteratorAny_chunksExactU8.lean:21`), passed directly. | Rust `slice::chunks_exact` iterator stdlib semantics. |
| `ContractReserve` | `AspisX1.alloc.vec.Vec.try_reserve_exact` | B, C | **ADOPTED ROW**: `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` (`contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean:23`), passed directly. | Rust `Vec::try_reserve_exact` allocator stdlib semantics. |
| `eqRow` | `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | A, B, C | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyEq` (`contracts/SdkTypeModels_poolPubkeyEq.lean:10`), passed directly. | `Pubkey` is a 32-byte value type with structural equality. |
| `bytesRow` | `Pubkey.to_bytes`, `Pubkey.new_from_array` | A, B, C | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyBytes` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:9`), passed directly. | `Pubkey::new_from_array` and `to_bytes` are mutual inverses. |
| `clone` | `AccountInfo.Insts.CoreCloneClone.clone` | C | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` (`contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean:11`), passed directly. | `AccountInfo::clone` copies handle fields (`Rc::clone` on cells). |
| `metas` | `AccountMeta.new`, `AccountMeta.new_readonly` | C | **ADOPTED ROW**: `AspisContracts.SdkInstructionBuilders.poolAccountMeta` (`contracts/SdkInstructionBuilders_poolAccountMeta.lean:9`), passed directly. | `AccountMeta::new` / `new_readonly` record pubkey, signer, writable flags. |
| `builders` | System builders (`create_account*`, `transfer`, `allocate*`, `assign*`) & `system ≠ token` | C | **ADOPTED ROW BUNDLE**: `SystemBuilders12` (`AspisVaultPoolFold12.lean:13`) = 7 adopted `AspisContracts.SdkInstructionBuilders.pool*` (`contracts/SdkInstructionBuilders_pool*.lean:8`) + adopted `AspisContracts.SdkConstant.poolSystemTokenDistinct` (`contracts/SdkConstant_poolSystemTokenDistinct.lean:8`). | `solana_system_interface` builders always set `program_id = system_program::id()`, distinct from SPL Token. |
| `createBoundary` | `account_write.invoke_signed_copy_v1` | C | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15`), at `createExecute`. | `account_write.rs` invokes `invoke_signed` then snapshots the copied account. |
| `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta` | Writable metas of `create_account_with_seed`, `allocate_with_seed`, `assign_with_seed`, `transfer` | C | **ADOPTED ROWS (4)**: `AspisContracts.SdkInstructionBuilders.{createWithSeedWritable, allocateWithSeedWritable, assignWithSeedWritable, transferWritable}` (`contracts/SdkInstructionBuilders_*Writable.lean:11`), passed directly. | System instruction builders mark only payer/from and target/to writable. |
| `verifierBoundary` | `account_write.invoke_for_return_data_v1` | C | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke` (`contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean:23`), at `invoke`. | `invoke_for_return_data_v1` clears return data, calls `invoke`, and reads return data. |
| `borrowCarried` | `AccountInfo.try_borrow_data`, `Ref.deref` | C | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes` (`contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:14`), at `cellBytes`. | `RefCell::try_borrow` dereferences to the cell's current byte slice. |
| `hDestBytes` | `Pubkey.new_from_array pub.destination_token_account = .ok (a 12).key` | A, B, C | **INSTANCE OF ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyBytes.2` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:12`) at `bytes := pub.destination_token_account`, binding `(a 12).key` to the returned `key`. | Constructing `Pubkey` from 32 destination bytes succeeds and equals `(a 12).key`. |
| `hMasterBytes` | `Pubkey.to_bytes (a 0).key = .ok masterBytes` | A, B, C | **INSTANCE OF ADOPTED ROW** *(when `(a 0).key` comes from `new_from_array masterBytes`)*: `AspisContracts.SdkTypeModels.poolPubkeyBytes.2` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:12-13`) at `bytes := masterBytes`; totality of `to_bytes` on an arbitrary unconstrained `Pubkey` is **`NOT-A-ROW`**. | Reading the 32 bytes of the master `Pubkey` always succeeds. |
| `hStackH` | `processor.runtime_stack_height_v1 = .ok stackH` | A, B, C | **INSTANCE OF ADOPTED ROW**: `AspisContracts.RuntimeStackHeight.stackHeightAt` (`contracts/RuntimeStackHeight_stackHeightAt.lean:18`) at `observe := fun _ => processor.runtime_stack_height_v1`, `calls := [eWithdraw]`, `n := 0`, `depth := stackH`. | Top-level Solana instruction runs at stack height 1. |
| `lamportsCarried` | `AccountInfo.impl.lamports` ↔ `cellLamports` | C | **`NOT-A-ROW`** (`PoolNativeLamportBounds32.lean:30`, defined in `ds-inv`, not a standalone adopted file in `contracts/`). | `AccountInfo::lamports()` reads the `Rc<RefCell<&mut u64>>` lamport cell. |
| `hSysId` | `solana_sdk_ids.system_program.id = .ok sysId` | A, B, C | **`NOT-A-ROW`** as a standalone existence row (`SystemBuilders12` yields `∃ sys, system_program.id = .ok sys` only conditional on a builder returning `.ok`). | `system_program::id()` is a pure 32-byte constant. |
| `hTokId` | `vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId` | C | **`NOT-A-ROW`** (no standalone constant-evaluation row in `contracts/`). | `LEGACY_SPL_TOKEN_PROGRAM_ID` is a pure 32-byte constant. |
| `hLamAll` | `∀ i : Fin 15, AccountInfo.impl.lamports (a i) = .ok (lam0 i)` | A, B, C | **`NOT-A-ROW`** (no row in `contracts/` asserts `AccountInfo.impl.lamports` returns `.ok`). | Reading each of the 15 `AccountInfo` lamport fields succeeds. |
| `hSetRetClear`, `hSetRet` | `solana_program.program.set_return_data ... = .ok ()` | A, B, C | **`NOT-A-ROW`** (`RuntimeReturnData.paymentSetWrite` assumes `= .ok ()`, does not assert totality). | Solana `sol_set_return_data` succeeds on empty slice and 32-byte result. |
| `hTxLevel` | `solana_instruction.TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH` | A, B, C | **`NOT-A-ROW`** (`RuntimePoolNestedOutcome15` assumes `= .ok top`, does not assert constant value `1`). | `TRANSACTION_LEVEL_STACK_HEIGHT` is constant `1usize`, matching `stackH`. |
| `hClockGet`, `hRentGet`, `hRent` | `Clock::get = .ok (.Ok clock)`, `Rent::get = .ok (.Ok rent)`, `Rent::minimum_balance rent 0 = .ok 890880` | A, B, C | **`NOT-A-ROW`** (no sysvar totality or 0-byte rent-minimum row in `contracts/`). | Solana sysvars always succeed; 0-byte rent-exempt minimum is 890,880 lamports. |
| `hVEmpty`, `hDEmpty` | `AccountInfo.data_is_empty (a 11) = .ok true`, `AccountInfo.data_is_empty (a 12) = .ok true` | A, B, C | **`NOT-A-ROW`** (no `data_is_empty` evaluation row in `contracts/`). | Native SOL vault PDA and destination System account have 0-byte data. |
| `hTrW` | `account_write.transfer_lamports_v1 (a 11) (a 12) 2000000#u64 = .ok (.Ok ())` | A, B, C | **`NOT-A-ROW`** (`transferLamportsPoolFnV2` specifies post-state GIVEN `.ok (.Ok ())`, not success existence). | `5_890_880 ≥ 2_000_000` and `1_000_000 + 2_000_000 < 2^64` on writable `(a 11, a 12)` (no constraint on any other `(toAcc, amt)`). |
| `hAddr` | `vault.native_vault_address_ok_v1 ... = .ok true` | A, B, C | **`NOT-A-ROW`** (calls opaque `Pubkey.create_program_address`). | `(a 11).key` is the derived PDA `["pool_v1_native_vault", master]` with bump `0`. |
| `hCellBytes11`, `hDataVec` | `(cellBytes (a 11).data).val = []` and `∀ i, ∃ v : Vec U8, v.deref = cellBytes (a i).data` | C | **`NOT-A-ROW`** (concrete data-cell realization for `EntryData`). | Each account's borrowed byte slice is backed by a finite byte vector, empty for `(a 11)`. |
| `hLoad`, `hPage`, `hPayer`, `hCarrier`, `hMarkerPlan`, `hMarkerCreate`, `hVerify`, `hWrite` | Composite Pool `ASQ8` handler stages returning `.ok (.Ok ...)` on `Entry15 a` | A, B, C | **`NOT-A-ROW`** (depend on opaque `try_borrow_data`, `create_program_address`, `create_with_seed`, `invoke_signed_copy_v1`, `invoke_for_return_data_v1`, `write_account_data_v1`). | Standard Pool `ASQ8` deserialization, PDA-marker creation, verifier CPI, and account-write stages succeed on a well-formed 15-account Native SOL withdrawal. |
| `hEncode`, `hC0Data`, `hAcceptH0` | Pool request encoding + concrete accepting `AspisX1` proof witness `bytes0` at oracle `H0` | B, C | **`NOT-A-ROW`** (completeness / witness-existence at `H0`; `F4`). | Pool encodes the 388-byte terminal request passed via CPI to `AspisX1`, and a valid proof generated against oracle `H0` is accepted by `Stage2.entry`. |

*(Inside (C)'s proof, `RuntimeFaithfulPool33`, `transferLamportsPoolFnV2`, `poolFrame12`, `PoolCpiOwnerWriteRow` [= `CandidateRuntimePoolOwnerWrite`], `EntryData`, `EntryLamports`, `poolInvokeUnsignedFrame`, `poolInvokeSignedFrame`, `copyOneFrame`, `poolInvokeFrame`, `RuntimeAtomic6`, and `nativeVaultOutsideRuleV2` are all **PROVED** for the exhibited concrete model `(u0, s0, v0, w0, concreteNativePost, stEntry, stPost, eWithdraw)`, NOT assumed as extra hypotheses.)*

### 4.2 6-Account Real Native Deposit (`AS8D`) Non-Vacuity Theorems (Round 5)

All three Round 5 real native deposit (`AS8D`, `is_native_sol_identity_v1 = true`, `ts = [t]`) non-vacuity theorems —
- **(D)** `faithfulPoolVaultBundle_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:855`),
- **(E)** `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:1439`), and
- **(F)** `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6` (`proofs/end-to-end/E2ENativeDepositNonVacuity.lean:1624`)

— discharge repaired `UnsignedCopyTwoVaultReadback` and `FaithfulPoolVaultBundle` **NON-VACUOUSLY** (`load_deposit_inputs_v1` returns `.ok (.Ok inputs)` and `uDeposit` genuinely moves `2_000_000` lamports from `a 3` to `a 4`), **non-vacuous RELATIVE TO the listed SDK rows** (and flagged `NOT-A-ROW` opaque premises) below:

| Parameter | Opaque SDK / Runtime Call(s) | In | Status & Adopted Row (`name`, `file:line`, concrete args) or `NOT-A-ROW` | Why the Deployed Program / Runtime Meets It |
|---|---|---|---|---|
| `ContractAny` | `AspisX1.core.iter.traits.iterator.Iterator.any.default` | E, F | **ADOPTED ROW**: `AspisContracts.CoreIteratorAny.chunksExactU8` (`contracts/CoreIteratorAny_chunksExactU8.lean:21`), passed directly. | Rust `slice::chunks_exact` iterator stdlib semantics. |
| `ContractReserve` | `AspisX1.alloc.vec.Vec.try_reserve_exact` | E, F | **ADOPTED ROW**: `AspisContracts.AllocatorABICompilerSourceToELF.tryReserveExact` (`contracts/AllocatorABICompilerSourceToELF_tryReserveExact.lean:23`), passed directly. | Rust `Vec::try_reserve_exact` allocator stdlib semantics. |
| `eqRow` | `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq` | D, E, F | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyEq` (`contracts/SdkTypeModels_poolPubkeyEq.lean:10`), passed directly. | `Pubkey` is a 32-byte value type with structural equality. |
| `bytesRow` | `Pubkey.to_bytes`, `Pubkey.new_from_array` | D, E, F | **ADOPTED ROW**: `AspisContracts.SdkTypeModels.poolPubkeyBytes` (`contracts/SdkTypeModels_poolPubkeyBytes.lean:9`), passed directly. | `Pubkey::new_from_array` and `to_bytes` are mutual inverses. |
| `clone` | `AccountInfo.Insts.CoreCloneClone.clone` | D, E, F | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.poolAccountInfoClone` (`contracts/S2TrustedSdkBorrow_poolAccountInfoClone.lean:11`), passed directly (used concretely to prove `DepositInfos6 a = [a 3, a 4, a 5]`). | `AccountInfo::clone` copies handle fields (`Rc::clone` on cells). |
| `metas` | `AccountMeta.new`, `AccountMeta.new_readonly` | D, E, F | **ADOPTED ROW**: `AspisContracts.SdkInstructionBuilders.poolAccountMeta` (`contracts/SdkInstructionBuilders_poolAccountMeta.lean:9`), passed directly. | `AccountMeta::new` / `new_readonly` record pubkey, signer, writable flags. |
| `builders` | System builders & `system ≠ token` | D, E, F | **ADOPTED ROW BUNDLE**: `SystemBuilders12` (`AspisVaultPoolFold12.lean:13`) = 7 adopted `AspisContracts.SdkInstructionBuilders.pool*` + adopted `AspisContracts.SdkConstant.poolSystemTokenDistinct`. | `solana_system_interface` builders always target `system_program::id()`, distinct from SPL Token. |
| `createBoundary` | `account_write.invoke_signed_copy_v1` | D, E, F | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_S2TrustedSdkBorrow.invokeSignedCopyOne createExecute` (`contracts/RuntimeCpi_S2TrustedSdkBorrow_invokeSignedCopyOne.lean:15`), at `createExecute`. | `account_write.rs` invokes `invoke_signed` then snapshots the copied account. |
| `createMeta`, `allocateMeta`, `assignMeta`, `transferMeta` | System instruction writable metas | D, E, F | **ADOPTED ROWS (4)**: `AspisContracts.SdkInstructionBuilders.{createWithSeedWritable, allocateWithSeedWritable, assignWithSeedWritable, transferWritable}` (`contracts/SdkInstructionBuilders_*Writable.lean:11`), passed directly. | System builders mark only payer/from and target/to writable. |
| `verifierBoundary` | `account_write.invoke_for_return_data_v1` | D, E, F | **ADOPTED ROW**: `AspisContracts.RuntimeCpi_RuntimeReturnData.invokeForReturnData invoke` (`contracts/RuntimeCpi_RuntimeReturnData_invokeForReturnData.lean:23`), at `invoke`. | `invoke_for_return_data_v1` clears return data, calls `invoke`, and reads return data. |
| `borrowCarried` | `AccountInfo.try_borrow_data`, `Ref.deref` | D, E, F | **ADOPTED ROW**: `AspisContracts.S2TrustedSdkBorrow.PoolBorrowCarried cellBytes` (`contracts/S2TrustedSdkBorrow_PoolBorrowCarried.lean:14`), at `cellBytes`. | `RefCell::try_borrow` dereferences to the cell's byte slice. |
| `hStackH` | `processor.runtime_stack_height_v1 = .ok stackH` | D, E, F | **INSTANCE OF ADOPTED ROW**: `AspisContracts.RuntimeStackHeight.stackHeightAt` (`contracts/RuntimeStackHeight_stackHeightAt.lean:18`) at `observe := fun _ => processor.runtime_stack_height_v1`, `calls := [eDeposit]`, `n := 0`, `depth := stackH`. | Top-level Solana instruction runs at stack height 1. |
| `lamportsCarried` | `AccountInfo.impl.lamports` ↔ `cellLamports` | D, E, F | **`NOT-A-ROW`** (`PoolNativeLamportBounds32.lean:30`, defined in `ds-inv`, not a standalone adopted file in `contracts/`). | `AccountInfo::lamports()` reads the `Rc<RefCell<&mut u64>>` lamport cell. |
| `hSysId`, `hTokId` | `system_program.id = .ok sysId`, `LEGACY_SPL_TOKEN_PROGRAM_ID = .ok tokId` | D, E, F | **`NOT-A-ROW`** (standalone constant-existence rows not in `contracts/`). | Pure 32-byte constants. |
| `hLamAll` | `∀ i : Fin 6, AccountInfo.impl.lamports (a i) = .ok (lam0 i)` | D, E, F | **`NOT-A-ROW`** (totality of `AccountInfo.impl.lamports`). | Reading each of the 6 `AccountInfo` lamport fields succeeds. |
| `hCellBytes4`, `hDataVec` | `(cellBytes (a 4).data).val = []` and `∀ i : Fin 6, ∃ v : Vec U8, v.deref = cellBytes (a i).data` | D, E, F | **`NOT-A-ROW`** (concrete data-cell realization for `EntryData`). | Each account's borrowed byte slice is backed by a finite byte vector, empty for native vault `(a 4)`. |
| `hSetRetClear`, `hTxLevel` | `set_return_data empty = .ok ()`, `TRANSACTION_LEVEL_STACK_HEIGHT = .ok stackH` | D, E, F | **`NOT-A-ROW`** (syscall totality / constant value `1usize`). | `sol_set_return_data(&[])` succeeds; top-level stack height is `1usize`. |
| `hRentGet`, `hRent` | `Rent::get = .ok (.Ok rent)`, `Rent::minimum_balance rent 0 = .ok 890880#u64` | D, E, F | **`NOT-A-ROW`** (sysvar totality & 0-byte rent-exempt minimum; `Clock::get` is NOT needed for `AS8D`). | `Rent` sysvar succeeds; 0-byte rent-exempt minimum is 890,880 lamports. |
| `hVEmpty` | `AccountInfo.data_is_empty (a 4) = .ok true` | D, E, F | **`NOT-A-ROW`** (no `data_is_empty` evaluation row in `contracts/`). | Native SOL vault PDA has 0-byte data. |
| `hVaultPda` | `vault.pool_v1_native_vault_address program_id (a 0).key = .ok ((a 4).key, vaultBump)` | D, E, F | **`NOT-A-ROW`** (calls opaque `Pubkey.as_ref` + `Pubkey.find_program_address`). | `(a 4).key` is the canonical PDA `["aspis-pool-native-vault-v1", master]`. |
| `hTransferIx` | `solana_system_interface.instruction.transfer (a 3).key (a 4).key 2000000#u64 = .ok transferIx` | D, E, F | **`NOT-A-ROW`** (existence of transfer instruction; `SystemBuilders12` / `transferWritable` are success-only). | `system_interface::instruction::transfer` succeeds for any keys and u64 lamports. |
| `hTransferWritableFrom`, `hTransferWritableTo` | `instructionWritable transferIx (a 3).key`, `instructionWritable transferIx (a 4).key` | D, E, F | **`NOT-A-ROW`** (adopted `SdkInstructionBuilders.systemMetasExist33` at `contracts/SdkInstructionBuilders_systemMetasExist33.lean:23-25` asserts pubkey occurrence without `is_writable = true`). | Pinned `solana-system-interface 1.0.0 src/instruction.rs:816-819` builds `AccountMeta::new(*from_pubkey, true)` and `AccountMeta::new(*to_pubkey, false)`, both setting `is_writable = true`. |
| `hClone3`, `hClone4`, `hClone5` | `∃ c b, AccountInfo.clone (a i) = .ok (c, b)` for `i ∈ {3, 4, 5}` | D, E, F | **`NOT-A-ROW`** (totality of `AccountInfo.clone`; adopted `poolAccountInfoClone` specifies equality GIVEN `.ok`). | `AccountInfo::clone` is infallible (`Rc::clone`). |
| `hInvoke` | `account_write.invoke_copy_two_v1 transferIx (Array.to_slice (DepositInfos6 a)) 0#usize 1#usize = .ok (.Ok (sourceAfter, vaultAfter))` | D, E, F | **`NOT-A-ROW`** (concrete System `transfer` CPI execution returning post-copies). | System `transfer` moves `2_000_000` lamports from writable signer `(a 3)` (`10_000_000 → 8_000_000`) to writable `(a 4)` (`890_880 → 2_890_880`), preserving `(a 4)`'s owner `program_id` and empty data. |
| `hLoad`, `hPage`, `hWriteDep` | Composite Pool `AS8D` stages (`load_deposit_inputs_v1`, `validate_lane_current_page`, `write_deposit_accounts_v1`) on `Entry6 a` | D, E, F | **`NOT-A-ROW`** (depend on opaque `try_borrow_data`, `data_len`, `write_account_data_v1`). | Standard Pool `AS8D` deserialization, root-page validation, and lane/page writes succeed on a well-formed 6-account same-page Native SOL deposit. |

*(Inside the proofs of (D), (E), (F), `RuntimeFaithfulPool33`, repaired `UnsignedCopyTwoVaultReadback` [discharged NON-vacuously!], `ClusterRentMinAt`, `transferLamportsPoolFnV2`, `poolFrame12`, `PoolCpiOwnerWriteRow` [= `CandidateRuntimePoolOwnerWrite`], `EntryOwner8`, `EntryData`, `EntryLamports`, `poolInvokeUnsignedFrame`, `poolInvokeSignedFrame`, `copyOneFrame`, `poolInvokeFrame`, `RuntimeAtomic6`, and `nativeVaultOutsideRuleV2` are all **PROVED** for the exhibited concrete model `(uDeposit, s0, v0, w0, concreteNativePost, stEntry, stPost, eDeposit)`, with ZERO accepting verifier oracle `H0` needed.)*

---

## 5. `#print axioms` Audit by Kind (`E2EExhAudit.lean`, 94 Audited Theorems)

All **94** audited theorems in `proofs/end-to-end/E2EExhAudit.lean` (78 from Rounds 1–4 + 16 new Round 5 theorems in `E2ENativeDepositNonVacuity.lean` including `round4_unconstrained_readback_unsatisfiable`, `faithfulPoolVaultBundle_nonvacuous_deposit6`, `native_debits_backed_unaided_exhausted_faithful_multiIx_nonvacuous_deposit6`, and `native_debits_backed_unaided_exhausted_faithful_nonvacuous_deposit6`) compiled with `exit=0` and **0** `sorryAx`, **0** `Lean.ofReduceBool`/`Lean.trustCompiler` (`native_decide`), and **0** new/custom axioms. Distinct axioms across all 94 theorems (76 total — identical set to Rounds 3–4):

- **Lean standard axioms (3)**: `propext`, `Classical.choice`, `Quot.sound`.
- **Shared Solana SDK translated-library externals (6)**: `solana_hash.Hash`, `solana_pubkey.Pubkey`, `solana_pubkey.Pubkey.Insts.CoreCmpPartialEqPubkey.eq`, `solana_pubkey.Pubkey.Insts.CoreConvertAsRefSliceU8.as_ref`, `solana_sdk_ids.bpf_loader_upgradeable.id`, `solana_sha256_hasher.hashv`.
- **Verifier (`AspisX1`) translated-library externals (12)**: `AspisX1.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`, `AspisX1.alloc.collections.TryReserveError`, `AspisX1.alloc.vec.Vec.into_boxed_slice`, `AspisX1.alloc.vec.Vec.try_reserve_exact`, `AspisX1.core.hint.black_box`, `AspisX1.core.iter.traits.iterator.Iterator.any.default`, `AspisX1.core.str.Str.as_bytes`, `AspisX1.solana_msg.sol_log`, `AspisX1.solana_program_error.ProgramError.Insts.CoreCloneClone.clone`, `AspisX1.solana_pubkey.Pubkey.create_program_address`, `AspisX1.solana_pubkey.Pubkey.new_from_array`, `AspisX1.solana_pubkey.Pubkey.to_bytes`.
- **Pool (`AspisX2`) translated-library externals (55)**: `AspisX2.BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from`, `AspisX2.account_write.{invoke_copy_two_v1, invoke_copy_v1, invoke_for_return_data_v1, invoke_signed_copy_owner_and_account_v1, invoke_signed_copy_two_v1, invoke_signed_copy_v1, transfer_lamports_v1, write_account_data_v1}`, `AspisX2.alloc.rc.Rc`, `AspisX2.alloc.vec.Vec.into_boxed_slice`, `AspisX2.core.cell.{Ref, Ref.Insts.CoreOpsDerefDeref.deref, RefCell}`, `AspisX2.core.slice.{Slice.chunks, iter.Chunks, iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next}`, `AspisX2.core.str.{converts.from_utf8, error.Utf8Error}`, `AspisX2.processor.runtime_stack_height_v1`, `AspisX2.solana_account_info.AccountInfo.{Insts.CoreCloneClone.clone, data_is_empty, data_len, impl.lamports, try_borrow_data}`, `AspisX2.solana_clock.Clock.Insts.Solana_sysvarSysvar.get`, `AspisX2.solana_hash.Hash.to_bytes`, `AspisX2.solana_instruction.{TRANSACTION_LEVEL_STACK_HEIGHT, account_meta.AccountMeta.new, account_meta.AccountMeta.new_readonly}`, `AspisX2.solana_program.program.{invoke, invoke_signed, set_return_data}`, `AspisX2.solana_pubkey.Pubkey.{create_program_address, create_with_seed, find_program_address, from_str_const, new_from_array, to_bytes}`, `AspisX2.solana_rent.Rent{, .Insts.Solana_sysvarSysvar.get, .is_exempt, .minimum_balance}`, `AspisX2.solana_sdk_ids.{bpf_loader.id, loader_v4.id, native_loader.id, system_program.id, sysvar.instructions.ID}`, `AspisX2.solana_system_interface.instruction.{allocate, allocate_with_seed, assign, assign_with_seed, create_account, create_account_with_seed, transfer}`.

---

## 6. Build Receipts (Round 5 Fresh Sealed Root on Top of Sealed `r4` & `pnland`)

- **Round 5 Environment (incremental, 4 new/changed modules only)**: fresh sealed root `OFFLOADS/codex-e2e-exh-20261209-r5/objects` (`.format = pin3`, `.sealed`, **4 `.olean`s sealed**) on top of read-only sealed `OFFLOADS/codex-e2e-exh-20261209-r4/objects` (`.format = pin3`, 14 unchanged `.olean`s reused read-only), read-only sealed `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (`.format = pin3`, verified sha256 prefixes: `ProverAspis/Funs.olean` `fb2d5ba475b3c803`, `AspisX1/Funs.olean` `ee31e512378a4e89`, `AspisX2/Funs.olean` `910d1db8b4912226`), and the Aeneas/Mathlib library roots from `OFFLOADS/codex-e2e-pin-20261209/paths.txt`. Closure check: `roots: 1, local: 4, prebuilt: 12, ambiguous: 0, missing: 0`.
- **Runner & caps (Round 5)**: shared `lane_run.py` revision 9, sha256 `a4552d8136e88e79bf105dfb1e9464cde053edf76fa573aa7519c8ce837470a7`, `cpu_quota="150%"`, `nice=19`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `disk_floor_gib=60`, compiled sequentially ONE module at a time. Host free disk after completion: `72,957 MiB` (`71.25 GiB` ≥ `60 GiB`).

| Target (Round 5 Sealed `r5`) | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source sha256 (prefix) | Closure sha256 (prefix) | `.olean` sha256 (prefix) |
|---|---:|---:|---:|---:|---|---|---|
| `E2ERuntimeFaithfulVaultEffect.lean` | 0 | 24.79 | 5,672,140 | 0 | `3c94d3e59772` | `9a0af6d6ecdd` | `3e581336d34c` |
| `E2ENativeFaithfulJoin.lean` | 0 | 5.39 | 5,268,848 | 0 | `c850da566331` | `910adec40839` | `b94c52c9f879` |
| `E2ENativeDepositNonVacuity.lean` | 0 | 5.73 | 5,259,864 | 0 | `f0bae8bea463` | `49bcd36099d4` | `1babbfe5243c` |
| `E2EExhAudit.lean` | 0 | 3.15 | 5,144,756 | 0 | `6b6de2c6bf8a` | `ce00b5566f3a` | `8f221fbd3fa7` |

### 6.1 Round 4 Base Sealed Root (`OFFLOADS/codex-e2e-exh-20261209-r4/objects`, Read-Only Lower Root)

- **Environment**: fresh sealed root `OFFLOADS/codex-e2e-exh-20261209-r4/objects` (`.format = pin3`, **17 `.olean`s sealed**) on top of sealed READ-ONLY `OFFLOADS/pnland-ed79a5b0bb9/stage/objects` (`.format = pin3`, verified sha256 prefixes: `ProverAspis/Funs.olean` `fb2d5ba475b3c803`, `AspisX1/Funs.olean` `ee31e512378a4e89`, `AspisX2/Funs.olean` `910d1db8b4912226`) and the Aeneas/Mathlib library roots from `OFFLOADS/codex-e2e-pin-20261209/paths.txt`. Closure check: `roots: 1, local: 17, prebuilt: 33, ambiguous: 0, missing: 0`.
- **Runner & caps**: shared `lane_run.py` revision 8, sha256 `cdda8a6cf94a4bf2f659109b612653b7c36010cfb77f1ad0e629fb44db0a053b`, `MemoryHigh=6G`, `MemoryMax=8G`, `MemorySwapMax=0`, `-M7000`, `disk_floor_gib=60` (owner policy, 9 Dec). Host free disk after completion: `73,118 MiB` (`71.40 GiB` ≥ `60 GiB`).
- **Checked-out `ds-inv` closure** (from `archive/codex/ds-inv-20261208`, tip `7f7ddd1594d`, none already on `main`):
  - `proofs/sequence-invariants/PoolCombinedNative32.lean` (mechanical 9-Dec-pin rebase)
  - `proofs/sequence-invariants/PoolDispatchAndInit6.lean` (mechanical 9-Dec-pin rebase)
  - `proofs/sequence-invariants/PoolInvocationEnv7.lean` (mechanical 9-Dec-pin rebase)
  - `proofs/sequence-invariants/PoolNativeLamportBounds32.lean` (unchanged)

| Target | Exit | Wall (s) | Peak RSS (KiB) | Swap | Source sha256 (prefix) | Closure sha256 (prefix) |
|---|---:|---:|---:|---:|---|---|
| `PoolCombinedNative32.lean` | 0 | 7.75 | 4,719,988 | 0 | `37aab21346da` | `4e7462ce433b` |
| `PoolDispatchAndInit6.lean` | 0 | 4.36 | 4,831,636 | 0 | `654d188fc80c` | `544b0715dd31` |
| `PoolInvocationEnv7.lean` | 0 | 9.29 | 4,915,988 | 0 | `c4429324c7cc` | `738528157697` |
| `PoolNativeLamportBounds32.lean` | 0 | 4.32 | 4,692,472 | 0 | `c1de2903354c` | `413e77c62f85` |
| `E2ENativeCounterexample.lean` | 0 | 7.30 | 4,664,296 | 0 | `c2ddd207920d` | `ea3fff8db55c` |
| `E2ENativeDispatchExhaustiveness.lean` | 0 | 7.83 | 4,785,972 | 0 | `da1fc6d4c263` | `0d1032dcde2d` |
| `E2EVerifierSoundness.lean` | 0 | 7.76 | 4,864,052 | 0 | `ee9af257a54a` | `0e494300bf41` |
| `E2ERequestCodecBridge.lean` | 0 | 16.05 | 4,482,572 | 0 | `b491bc4d3ce7` | `b321171ce9ee` |
| `E2ESplCustodyBridge.lean` | 0 | 4.22 | 5,128,148 | 0 | `0c2e6d2a6e04` | `ba23dee95c19` |
| `E2ENativeDebitsJoin.lean` | 0 | 5.61 | 5,160,256 | 0 | `1927ba4485ab` | `b42dcfba1c3f` |
| `E2ENativeExhaustedJoin.lean` | 0 | 6.81 | 5,196,936 | 0 | `2748b43c6228` | `c621be92e24c` |
| `E2ENativeWithdrawNonVacuity.lean` | 0 | 4.67 | 5,220,480 | 0 | `0d020f7d571c` | `be9b6a102deb` |
| `E2ENativeMultiIxSolvency.lean` | 0 | 2.32 | 5,148,508 | 0 | `4d97d5ad1962` | `bcb4be14a0f4` |
| `E2EForeignPoolCpis.lean` | 0 | 21.50 | 5,126,496 | 0 | `745497f85b8d` | `1e6a2a771ded` |
| `E2ERuntimeFaithfulVaultEffect.lean` | 0 | 23.22 | 5,687,900 | 0 | `fb3e57bb9ad5` | `002b53d5e783` |
| `E2ENativeFaithfulJoin.lean` | 0 | 5.23 | 5,269,048 | 0 | `9e43d47f95c7` | `e0a166348e8b` |
| `E2EExhAudit.lean` | 0 | 2.96 | 5,141,676 | 0 | `7a9d4fa455b6` | `3f5dc7856324` |
