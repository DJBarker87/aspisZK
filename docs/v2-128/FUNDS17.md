# Genesis derivation, verifier RO boundary, and premise audit fixes on V2-PIN-5

We acted on the findings of [REFEREE-FUNDS16.md](REFEREE-FUNDS16.md) (`ACCEPT-WITH-FIXES`) on [V2-PIN-5](V2-PIN-5.md) (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`, verifier ELF `72256713`, Pool ELF `48502802`). First, we removed the derivable initial-state premises (`inv0`, `NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24`, `vaultEq`, and native-SOL `valid`) from the four headline theorems by deriving them from a real width-24 `AS2I` pool initialisation executed through the translated Pool entrypoint (`processor.process_instruction` / `process_pair_forest_initialize_w24`), leaving only the genuinely un-derivable pre-genesis deployment facts in `PreGenesisDeployment24` (**proved**). Second, we removed the caller-supplied `cpi` map and the `AcceptedW24On` premise by deriving both from `PhysicalHistoryW24` and the adopted `Asq2VerifierCpiRow24`, dropped `hAsks` from unaided `v2_theoremA5_pin5`, linked `c.actual` to `c.recorded z` through the `REFINE` random-oracle bridge (`recordedHandler_iff_oracle_contains` and `sha_dispatch`), isolated the narrowest remaining RO-instantiation residual (`VerifierRoLogged24`), and proved explicit impossibility lemmas establishing why neither `VerifierRoLogged24` nor the `k`-slot submission premise `submittedOfSpend` can be derived from Pool or verifier execution alone (**proved**). Third, we applied all seven documentation and comment fixes from Section 6 of [REFEREE-FUNDS16.md](REFEREE-FUNDS16.md) to [FUNDS15.md](FUNDS15.md), [FUNDS16.md](FUNDS16.md), and [funds12/Isolation.lean](funds12/Isolation.lean), and asserted `0 < paid q.fee` directly alongside `0 < paid q.withdrawal` in the native-SOL witness conclusions (**proved**). All modified modules recompiled single-file inside fresh 6 GiB / 8 GiB zero-swap scopes on `BUILD_HOST` with exit code `0`, zero warnings, zero swaps, and exact equality with the 74-axiom unified `V2-PIN-5` baseline (**measured**).

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. The remaining open formal soundness obligation is prover-to-privacy coupling (`G.toExperiment.Coupling` from `AspisV2Prover/Funs.lean` `6dd16b61`), alongside the non-formal release obligations of binary-to-translation correspondence for the SBF v3 ELFs (`72256713`, `48502802`) and an analytical worst-case compute-unit ceiling.

Throughout this note, quantities are labelled **proved** (checked by Lean 4.36.0-rc2 on the pinned Aeneas translations) or **measured** (observed from hashing, compilation, lexical scans, or Lean probes).

## 1. Deriving genesis initial-state invariants from real `AS2I` execution

In [FUNDS16.md](FUNDS16.md), the four headline theorems accepted `vaultEq`, `valid`, `inv0`, `NoPoolCheckpointsAt24`, and `EmptyPoolLanesAt24` as explicit initial-state premises. In [funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean) and [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean), we derived all of them from a real width-24 `AS2I` initialisation executed through `processor.process_instruction` on a freshly deployed Pool program, matching V1's SPL soundness pattern ("starting from a real `AS8I`-initialised pool") (**proved**).

### Pre-genesis deployment facts kept explicit (`PreGenesisDeployment24`)

Facts that precede any Pool instruction cannot be derived from `AS2I` itself and are collected in `PreGenesisDeployment24 p sys spec sPre` (`funds11/OrderedHistory.lean`):

- **Both native SOL and legacy SPL**: `FreshPoolProgram24 p sPre` states that the newly deployed Pool program `p` owns no accounts on-chain before `AS2I` runs (`∀ k, (sPre k).copied_owner ≠ p`).
- **Native SOL (`.native vaultKey`)**: no further pre-genesis deployment premise is required (`spec.valid = True`).
- **Legacy SPL (`.spl token sys' incinerator sv initial`)**: static key validity (`sys' = sys ∧ SplVaultSpecValid24 p token sys incinerator sv`), legacy SPL Token program identity (`vault.LEGACY_SPL_TOKEN_PROGRAM_ID = .ok token`), and pre-genesis authority PDA owner safety (`SafeAuthorityOwner24 p token sys (sPre sv.authorityKey)`, required because the authority PDA is derived in `AS2I` as an instruction data argument to `InitializeAccount3` rather than passed as an `AccountInfo`).

### Adopted V1 SDK rows wired into `AS2I` initialisation links

No new axioms and no new proposed rows were introduced. To read back the freshly created vault account after `AS2I` executes `create_initialize_accounts_24`, we wired two existing V1 owner-adopted SDK rows into `NativeInitLink24`, `SplInitLink24`, and `As2iGenesis24` (`funds11/RuntimeLinks.lean`):

- `PoolAccountMetaRow24` (V1 class-level SDK delegation, adopted 4/10/12 Nov 2026): specifies that `AccountMeta.new key is_signer` yields `{ pubkey := key, is_signer := is_signer, is_writable := true }`.
- `NativeInitVaultReadback24` (V1 `SignedCopyOwnerAndAccountReadbackRow24`, owner-adopted 19 Dec 2026): binds the `(retOwner, vaultCopy)` returned by `create_or_allocate_pda_copy_owner_and_account_v1` in `initialize_native_vault_account` to the post-creation state `s0 vaultAI.key`.
- Inside `SplInitLink24`, we also corrected the account-slice indices of `InitSplVaultCpiCall24` (`a[9] = mintAI`, `a[10] = vaultAI`, `a[11] = tokenAI`), proved `initSplVaultCpiCall24_unique`, and separated the two `plan.vault_prep` branches (`.InitializedEmpty` vs `.CreateAndInitialize`) with the already adopted `SPL-R1` (`SplR1_InvokeCopyOneReadback24`, 20 Dec 2026), `SPL-R2` (`SplR2_TokenCpiOwnerWrite24`, 20 Dec 2026), `UnseededWritableFrameRow24` (4/10/12 Nov 2026), and `NonPoolSplMintDecimalsRow24` (23 Dec 2026).

### Genesis derivation theorems

From `g : As2iGenesis24 p sys spec v cb cl sPre sInit` and `sdk : AdoptedV1SdkRows24 p sys cb rb cl`, we proved six derivation theorems in [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) (**proved**):

1. `as2i_genesis_derives_valid`: yields `spec.valid` (`trivial` for native SOL; `SplVaultSpecValid24` from `PreGenesisDeployment24` for SPL).
2. `as2i_genesis_derives_vaultEq`: unfolds `process_pair_forest_initialize_w24` and `require_exact_account_count` (`12` accounts for native SOL, `14` for SPL) to prove that the vault account index (`9` or `10`) is in bounds, then applies `hVaultMatch` in `As2iGenesis24.exec` to equate `v` and `spec.toVault`.
3. `as2i_genesis_derives_noPoolCheckpoints`: applies `allPoolCheckpointsAuthentic_preserved_init` to the empty pre-genesis state `FreshPoolProgram24 p sPre` to derive `NoPoolCheckpointsAt24 p sInit`.
4. `as2i_genesis_derives_emptyPoolLanes`: applies `allPoolLanesAuthentic_preserved_init` to `FreshPoolProgram24 p sPre` to derive `EmptyPoolLanesAt24 p masterKey sInit`.
5. `as2i_genesis_derives_inv0`: derives `spec.invariant sInit` directly by unfolding `process_pair_forest_initialize_w24`, `plan_initialize_accounts_24`, and `create_initialize_accounts_24`:
   - For native SOL, `FreshPoolProgram24` rules out `plan.vault_prep = .InitializedEmpty` (because `plan_native_vault_initialization` checks `vaultAI.owner = p`), forcing `.CreateAndInitialize`; `require_initialized_native_vault_copy_v1_owner` and `NativeInitVaultReadback24` establish `(s0 vaultKey).copied_owner = p`, which `write_preserves_owner` transports across `w0`..`w8` to `sInit`.
   - For legacy SPL, `require_unique_accounts_pairwise_ne_of_lt12` separates accounts `9`, `10`, and `11`; `require_token_program_account_sound` and `require_forest_mint_account_w24_sound` verify the readonly 82-byte initialised Mint account (`decimals ≤ 18`); both `plan.vault_prep` branches (`.InitializedEmpty` via `require_initialized_empty_vault_sound` and `SPL-R2`; `.CreateAndInitialize` via `initialize_vault_account_create`, `SPL-R1`, `PoolAccountMetaRow24`, `UnseededWritableFrameRow24`, and `require_initialized_empty_vault_copy_v1_sound`) establish `SplVaultShape24` and `SplMintDecimalsAt24` at `s0`, which `write_preserves_spl_shape` and `write_preserves_mint_decimals_of_hi_gt82` transport across `w0`..`w8` to `sInit`.
6. `as2i_genesis_derives_all`: bundles all five conclusions.

In [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) and [funds11/ComposedSoundness.lean](funds11/ComposedSoundness.lean), `AuthenticatedHistoryPostW24` (whose `nil` constructor takes neither `NoPoolCheckpointsAt24` nor `EmptyPoolLanesAt24`), `AuthenticatedHistoryFromAs2iW24`, and `GenesisOrderedNoteContext` wire the derived genesis facts into the chronological UTXO conservation bridge (**proved**).

## 2. Deriving `AcceptedW24On`, bridging `REFINE`, and characterising the residual game boundaries

In [funds12/CpiContext.lean](funds12/CpiContext.lean), we split the former `AcceptedW24OnRO` premise into its derivable execution half (`AcceptedW24On`) and its genuinely un-derivable random-oracle logging residual (`VerifierRoLogged24`), and clarified the game-definition status of `submittedOfSpend` and `wireAccounted` (**proved**):

1. **Derivation of canonical `cpi` and `AcceptedW24On`**: `genesis_derives_experiment_base` uses `PMF.support_nonempty E.law` and per-sample `As2iGenesis24` to derive `spec.valid`, `E.pool.vault = spec.toVault`, and `∀ s, spec.invariant (E.run s).initial`. Applying `physical_custody_w24` to `PhysicalHistoryW24` (which carries adopted `Asq2VerifierCpiRow24` on every `ASQ2` step) yields `AcceptedW24 E.pool.pid q` for every settled spend `q ∈ E.spends s`. `cpiOfGenesis` extracts the canonical executed CPI pair `(id, accounts)` via `acceptedW24_iff_exists_on`, and `acceptedW24On_of_genesis_history` derives `AcceptedW24On E.pool.pid q (cpi s q).1 (cpi s q).2` directly, eliminating both the `cpi` parameter and the `AcceptedW24On` premise from all four headline theorems (**proved**).
2. **`REFINE` random-oracle bridge**: `acceptedW24OnRO_of_sha_and_traceContains` and `verifierRoLogged24_iff_traceContains` connect `AcceptedW24On` (which gives `c.actual` on the pinned external `solana_sha256_hasher.hashv`) to `c.recorded z` (execution under `recordedHandler z`) using `V2.Refine.Iff.recordedHandler_iff_oracle_contains` (`refine/iff/InterfaceBridge.lean:611`) and `V2.Refine.Fwd8.sha_dispatch` (`refine/fwd8/Interleave8.lean:71`). Under any host SHA-256 instantiation `V2.Refine.SHA H` agreeing with a consistent trace `z` (`V2.Refine.Rev.TraceSound H z`), the narrowest residual `VerifierRoLogged24 id accounts q z` (`∀ c, InvokedOn id accounts q c → c.recorded z`) is equivalent to `V2.Refine.Fwd8.TraceContains z (V2.Refine.value ∘ H) (V2.Refine.OnlineProof.Requests c.pub (some c.slices) c.proof () H)` (**proved**).
3. **Why `VerifierRoLogged24` cannot be derived from Pool or verifier execution alone**: `recorded_empty_false_of_request` proves that for any `c : Call` and any total oracle `H` under which the verifier makes at least one SHA-256 request (`∃ k, k ∈ Requests c.pub (some c.slices) c.proof () H`), `¬ c.recorded []` holds regardless of `c.actual` (**proved**). Because `solana_sha256_hasher.hashv` is a fixed external axiom independent of the experiment's per-sample random-oracle trace `z`, linking `c.actual` to the sampled trace `E.trace s` (or public visible trace `(G.toExperiment.out s).1` for redirect simulation) requires a trace-logging premise.
4. **Elimination of `hAsks` from unaided `v2_theoremA5_pin5`**: unaided soundness and chronological conservation need `c.recorded (G.toExperiment.trace s)` on the full sample trace, not on the visible prefix `(G.toExperiment.out s).1`. `GenesisExecutedTraceRuntime` places `VerifierRoLogged24` directly on `G.toExperiment.trace s`, removing `hAsks` from `v2_theoremA5_pin5` (**proved**). Composed `v2_theoremB6_pin5` and `v2_theoremB6_pin5_level` continue to lift `GenesisExecutedVisibleRuntime` (where `roLoggedVisible` sits on `(G.toExperiment.out s).1` for redirect simulation) via `C.asks`.
5. **Why `submittedOfSpend` and `wireAccounted` belong to the security game definition**: `submittedOfSpend_impossible_zero_slots` proves that on an `ExecutedExperiment` with `k = 0` submission slots (`Fin 0`), `submittedOfSpend` is uninhabited whenever any spend settles, even when `As2iGenesis24` and `PhysicalHistoryW24` hold (**proved**). Both `submittedOfSpend` (binding each settled spend to one of the adversary's `k` submission slots in `G.submittedCalls`) and `wireAccounted` (bounding the adversary's metered query work by `U`) define the security game rather than following from on-chain execution.

## 3. Before and after: headline theorem signatures and premise tables

In [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean), the four headline theorems now take `GenesisExecutedTraceRuntime`, `GenesisExecutedPhysicalRuntime`, `GenesisExecutedVisibleRuntime`, and `GenesisOrderedNoteContext`. The post-genesis `FUNDS16` signatures are retained as `v2_theoremA5_pin5_postGenesis`, `v2_theoremA5_pin5_call_postGenesis`, `v2_theoremB6_pin5_postGenesis`, and `v2_theoremB6_pin5_level_postGenesis`, alongside the legacy `*_compat` corollaries.

### Before (`FUNDS16` headline signatures)

```lean
theorem v2_theoremA5_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : ExecutedVisibleRuntime G spec cpi)   -- carried vaultEq, valid, inv0, AcceptedW24OnRO
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance) :
    -- ctx carried NoPoolCheckpointsAt24 and EmptyPoolLanesAt24 in AuthenticatedHistoryW24.nil
    TheoremA5Result G.toExperiment spec events offers external allowance

theorem v2_theoremA5_pin5_call (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedPhysicalRuntime E spec cpi) : -- carried vaultEq, valid, inv0, AcceptedW24OnRO
    TheoremA5CallResult E spec cpi

theorem v2_theoremB6_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 G.toExperiment spec cpi events offers external allowance U
```

(`v2_theoremB6_pin5_level` had the same parameters with `OwnerNfPreLevel` and `NullifierCRLevel`.)

### After (`FUNDS17` headline signatures)

```lean
theorem v2_theoremA5_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : GenesisExecutedTraceRuntime G spec)   -- no cpi, no hAsks, no vaultEq/inv0/AcceptedW24On
    (ctx : GenesisOrderedNoteContext G.toExperiment spec masterKey events offers external allowance) :
    -- no NoPoolCheckpointsAt24, no EmptyPoolLanesAt24
    TheoremA5Result G.toExperiment spec events offers external allowance

theorem v2_theoremA5_pin5_call (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    (rt : GenesisExecutedPhysicalRuntime E spec) : -- no cpi, no vaultEq/inv0/AcceptedW24On/submittedOfSpend
    TheoremA5CallResult E spec rt.cpi

theorem v2_theoremB6_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : GenesisExecutedVisibleRuntime G spec)
    (ctx : GenesisOrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 G.toExperiment spec rt.cpi events offers external allowance U

theorem v2_theoremB6_pin5_level (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : GenesisExecutedVisibleRuntime G spec)
    (ctx : GenesisOrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 G.toExperiment spec rt.cpi events offers external allowance U
```

### Premise delta from `FUNDS16` to `FUNDS17`

| Premise | Status in `FUNDS16` | Status in `FUNDS17` | Change |
| --- | --- | --- | --- |
| `vaultEq` (`E.pool.vault = spec.toVault`) | Explicit named premise (all four) | **derived** | Derived from `AS2I` via `as2i_genesis_derives_vaultEq`. |
| `valid` (native SOL) | Explicit named premise (all four) | **derived** | Derived as `True` in `as2i_genesis_derives_valid` (static SPL key validity remains in `PreGenesisDeployment24`). |
| `inv0` (`spec.invariant (run s).initial`) | Explicit named premise (all four) | **derived** | Derived from `AS2I` via `as2i_genesis_derives_inv0`. |
| `NoPoolCheckpointsAt24` | Explicit named premise (A5, B6, B6_level) | **derived** | Derived from `AS2I` + `FreshPoolProgram24` via `as2i_genesis_derives_noPoolCheckpoints`. |
| `EmptyPoolLanesAt24` | Explicit named premise (A5, B6, B6_level) | **derived** | Derived from `AS2I` + `FreshPoolProgram24` via `as2i_genesis_derives_emptyPoolLanes`. |
| Caller-supplied `cpi` and `AcceptedW24On` | Explicit named premise (all four) | **derived** | Derived from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24` via `cpiOfGenesis` and `acceptedW24On_of_genesis_history`. |
| `hAsks` on unaided `v2_theoremA5_pin5` | Explicit named premise (A5) | **removed** | Replaced by full-trace `roLogged` in `GenesisExecutedTraceRuntime` (remains inside `C.asks` for B6 / B6_level). |
| `PreGenesisDeployment24` + `As2iGenesis24` | Absent (post-genesis assumed) | **explicit named premise** (all four) | Genuine pre-genesis deployment facts (`FreshPoolProgram24`, plus static SPL key/mint/authority facts) and executed `AS2I` genesis step. |
| `VerifierRoLogged24` (`roLogged` / `roLoggedVisible`) | Bundled inside `AcceptedW24OnRO` | **explicit named premise** (RO-logging boundary, all four) | Narrowed to `c.recorded z` alone; shown equivalent to `TraceContains` via `REFINE` and un-derivable from `c.actual` (`recorded_empty_false_of_request`). |
| `submittedOfSpend`, `wireAccounted`, `chargeLe`, `VerifierAllocations` | Explicit named premises | **explicit named premise** (unchanged) | Game-definition boundaries (`submittedOfSpend_impossible_zero_slots`, query work `U`, transcript allowance) and 19 Dec 2026 allocation policy (`refine/rev/RevFormat.lean:109-112`). |

### Complete premise classification for the four `FUNDS17` headline theorems

| Premise / component | Theorems | Category | Source and notes |
| --- | --- | --- | --- |
| `vaultEq`, `inv0`, `NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24`, native `valid` | All four (`NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24` on A5, B6, B6_level) | **derived** | Proved from real `AS2I` initialisation (`as2i_genesis_derives_all`, `funds11/OrderedHistory.lean`). |
| Canonical `cpi` (`cpiOfGenesis`) and `AcceptedW24On` | All four | **derived** | Proved from `PhysicalHistoryW24` + adopted `Asq2VerifierCpiRow24` (`acceptedW24On_of_genesis_history`, `funds12/CpiContext.lean`). |
| `JointExternalAgreement24`, `JointSha256Agreement`, `replayOn`, `replayVisible`, `TwoSliceAgreement`, `OtherCalls`, `exec.masterAI.key = masterKey`, `PoolSpendScaleMatch`, `CheckpointProvenance24`, `CheckpointLanesRootMatch24`, `SplMintDecimalsAt24` preservation, Poseidon2-24 refinement, `verify_return_data_w24_preserves_frontier`, metered `wireRunBatch` | All four (meter/bridge items on A5, B6, B6_level; `wireRunBatch` on B6, B6_level) | **derived** | Proved in `funds11/` and `funds12/` (unchanged from `FUNDS16`). |
| `AdoptedV1SdkRows24` and `PoolAccountMetaRow24` | All four | **adopted row** | V1 standing rows adopted 4/10/12 Nov 2026 (plus `StdBoxArrayFromVec8Preserve24` on 19 Dec 2026), retargeted in `funds11/RuntimeLinks.lean`. |
| `NativeInitVaultReadback24` (`SignedCopyOwnerAndAccountReadbackRow24`) | All four | **adopted row** | V1 owner-adopted 19 Dec 2026, wired into `NativeInitLink24` (`funds11/RuntimeLinks.lean`). |
| `AtomPoolOwnerWriteRow24`, `PreprocessFeePayerOwnerRow24`, `FailedTransactionRollbackRow24` | All four | **adopted row** | Adopted 8 Dec 2026, 13/14 Dec 2026, and 18 Nov 2026 (`funds11/RuntimeLinks.lean`). |
| `SPL-R1`..`SPL-R5` and `UnseededWritableFrameRow24` | All four | **adopted row** | `SPL-R1`..`SPL-R5` owner-adopted 20 Dec 2026; `UnseededWritableFrameRow24` adopted 4/10/12 Nov 2026 (`funds11/RuntimeLinks.lean`). |
| `NonPoolNoPoolOwnedForgeRow24`, `NonPoolSplMintDecimalsRow24` | All four | **adopted row** | Adopted 23 Dec 2026 (`funds11/RuntimeLinks.lean`). |
| `Asq2VerifierCpiRow24` (incl. `ForwardedLaneBorrowAgree24`) | All four | **adopted row** (toolchain boundary) | Adopted 23 Dec 2026 as V2 `ASQ2` specialisation of `CpiReturnDataAttributionRow` (13 Dec 2026) and `AgaveExecutesPoolEntrypointRow` (13/14 Dec 2026), with cross-crate `ForwardedLaneBorrowAgree24` and `ASQ24V01` prefix routing equivalence (`funds11/RuntimeLinks.lean`). |
| `PreGenesisDeployment24` and `As2iGenesis24` | All four | **explicit named premise** | Freshly deployed Pool program (`FreshPoolProgram24`), static SPL key/mint/authority deployment facts, and executed `AS2I` step (`funds11/OrderedHistory.lean`). |
| `VerifierRoLogged24` (`roLogged` / `roLoggedVisible`) | All four | **explicit named premise** (RO-logging boundary) | Narrowest trace-logging residual on `E.trace s` (A5, A5_call) or `(G.toExperiment.out s).1` (B6, B6_level) (`funds12/CpiContext.lean`). |
| `submittedOfSpend` | A5, B6, B6_level | **explicit named premise** (game definition) | Adversary `k`-submission-slot membership (`funds12/CpiContext.lean`). |
| `VerifierAllocations` | All four | **explicit named premise** | Rust allocator non-OOM premise at 120, 64, and 60 quintics (`refine/rev/RevFormat.lean:109-112`, 19 Dec 2026 allocation policy). |
| `chargeLe` | A5, B6, B6_level | **explicit named premise** | Transcript query-count bound `≤ allowance` inside `GenesisOrderedNoteContext` (`funds11/ComposedSoundness.lean`). |
| `wireAccounted` | B6, B6_level | **explicit named premise** (game definition) | Adversary work-accounting bound `U` on `meter` (`funds12/VariableRedirect.lean:1762`). |
| 71 pinned `V2-PIN-5` Rust/Solana external axioms (incl. 4 crate-local `AspisV2Pool.*`) | All four | **toolchain / external boundary** | Recorded by `#print axioms` alongside 3 standard Lean axioms (exact 74-axiom set in `joint-externals/axioms.txt`). |
| `Poseidon2OptionB3Bound` | A5, B6, B6_level | **named crypto assumption** | 5-game Option B3 Poseidon2-24 collision and zero-preimage bound `epsP2Coll24Real (external + allowance)`. |
| `OwnerNfPre` / `OwnerNfPreLevel`, `NullifierCR` / `NullifierCRLevel` | B6, B6_level | **named crypto assumption** | Poseidon2-24 owner-key preimage and nullifier collision resistance. |
| SHA-256 random-oracle model (`starkTerm Q k + shaTerm Q`) | All four | **named crypto assumption** | Fiat-Shamir Circle STARK soundness in the classical random-oracle model (`V2.Sound`). |
| `G.toExperiment.Coupling` | B6, B6_level | **open** | Prover-to-privacy distribution coupling from `AspisV2Prover/Funs.lean` (`6dd16b61`). |

## 4. Documentation fixes and non-vacuity witness scope

We applied every item from Section 6 of [REFEREE-FUNDS16.md](REFEREE-FUNDS16.md):

1. Reclassified `VerifierAllocations` in [FUNDS15.md](FUNDS15.md) and [FUNDS16.md](FUNDS16.md) to **explicit named premise** (19 Dec 2026 allocation policy) and fixed its path to `refine/rev/RevFormat.lean:109-112`.
2. Reclassified `wireAccounted` in [FUNDS15.md](FUNDS15.md) and [FUNDS16.md](FUNDS16.md) to **explicit named premise** (adversary work-accounting bound on `meter`).
3. Reclassified `AcceptedW24OnRO` / `acceptedVisibleRO`, `submittedOfSpend`, `vaultEq`, `valid`, `inv0`, `NoPoolCheckpointsAt24`, and `EmptyPoolLanesAt24` in [FUNDS15.md](FUNDS15.md) and [FUNDS16.md](FUNDS16.md) to **explicit named premise**, and added explicit rows for `hAsks` and `chargeLe`.
4. Corrected the copy-pasted 14 December adoption dates in [FUNDS16.md](FUNDS16.md) to match [funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean) (4/10/12 Nov, 18 Nov, 8 Dec, 13/14 Dec, 19 Dec, 20 Dec, and 23 Dec 2026), and reconciled `CpiReturnDataAttributionRow` to 13 December 2026 across [FUNDS16.md](FUNDS16.md), [FUNDS3.md](FUNDS3.md), [FUNDS11.md](FUNDS11.md), and [funds3/CpiBridgeO5.lean](funds3/CpiBridgeO5.lean).
5. Corrected [FUNDS16.md](FUNDS16.md) to describe the magic-byte proof in `allPoolLanesAuthentic_preserved_checkpoint` (`67#u8 ≠ 76#u8`, `77#u8 ≠ 80#u8`, `masterKey` byte `0 = 65#u8`), to name `cpiRow` inside `Asq2Execution24` rather than a `forward` field, and to record both the cross-crate conjunct `ForwardedLaneBorrowAgree24` and the `ASQ24V01` prefix routing equivalence of `Asq2VerifierCpiRow24`.
6. Stated the non-vacuity scope plainly in [FUNDS15.md](FUNDS15.md), [FUNDS16.md](FUNDS16.md), and here: the native-SOL three-step history (`NativeThreeStepWitness` in [funds11/NonVacuity.lean](funds11/NonVacuity.lean) and `NativeThreeStepOnWitness` in [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean)) and the SPL prefix `Step12Prefix` are given as witness structures with the payout branch conditional on one named hypothesis, backed by the signed devnet and LiteSVM payouts (owner decision of 18 December 2026, same scope as V1); only the SPL Step 3 withdrawal is replayed from captured bytes. We did not construct a new native payout byte witness. We asserted `0 < paid q.fee` directly in the native witness conclusions (`nonvacuity_theoremA5_V2_nondegenerate_native`, `nonvacuity_v2_theoremA5_pin5_funds12`, `nonvacuity_v2_theoremB6_pin5_adaptive_variable`, and `nonvacuity_v2_theoremB6_pin5_genesis`), and added `nonvacuity_v2_theoremB6_pin5_genesis` reusing `NativeThreeStepOnWitness` prepended with `As2iGenesis24` to instantiate all four `FUNDS17` headline theorems directly (**proved**); `nonvacuity_v2_theoremB6_pin5_genesis` accepts `g : As2iGenesis24 ...` and `hUniqueCpi` as parameters alongside `W` and the coupling and cryptographic parameters.
7. Updated the audit comment in [funds12/Isolation.lean](funds12/Isolation.lean#L117-L122) to name `Asq2VerifierCpiRow24`, `PoolAccountMetaRow24`, and `NativeInitVaultReadback24`, and enforced all three in the transitive BFS check.

## 5. Single-file recompilation, isolation probe, and `#print axioms` receipts on `V2-PIN-5`

Before compiling, `bash docs/v2-128/pin_check5.sh .` passed all 38 checks (**measured**). In a fresh scratch workspace on `BUILD_HOST` as `BUILD_USER` (using a dedicated object directory and verified `V2-PIN-5` translations `323ccaad` and `5b6689ea`, deleted after collecting receipts), every modified module and dependent module was recompiled sequentially as a single Lean process (`lean -j1 -M7000 -DElab.async=false`) inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` (**measured**). The two unchanged foundation modules (`funds11/EmptyRoots24` and `funds11/Poseidon24Ref`, byte-identical SHA-256) were also built cleanly into the scratch object directory and retain their verified `FUNDS16` timing rows. Every module exited `0` with `0` warnings and `0` swaps (**measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | Axiom reports |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| `funds11/EmptyRoots24` (unchanged) | 0 | 56.56 | 5,000,680 | 0 | `daae53fa4ec6a9ef0efb06398518ae556fcffbf25e26f22a3e899d1fd25fa84c` | 3 |
| `funds11/Poseidon24Ref` (unchanged) | 0 | 36.08 | 5,805,856 | 0 | `4eea9be2f16b9e24381fb46b9a167f8f615855691f577345f1e30e41395344fc` | 10 |
| `funds11/RuntimeLinks` | 0 | 44.68 | 2,944,604 | 0 | `f9d1d131d94eb6b5306cd0ce6951c83a983fa1a214350993371a35d1fe1aade9` | 32 |
| `funds11/PoolOpsRef` | 0 | 10.99 | 5,122,328 | 0 | `773fa5ebf32205c7ddf530a9838b5cff6ad1baf07ff41f21d7658e4c6d4228b5` | 19 |
| `funds11/OrderedHistory` | 0 | 105.01 | 6,309,452 | 0 | `9c21521ccbdc8c529713af80c1a95ed55d10a0b94d319971bfa368f8fa860266` | 61 |
| `funds11/ComposedSoundness` | 0 | 2.75 | 4,990,956 | 0 | `c622b933bf86d9975c5b0452e6da1599082114eb489c153f7aa9e083da8bb206` | 7 |
| `funds11/NonVacuity` | 0 | 103.60 | 5,233,092 | 0 | `4ee1da4e6477d73eaf04a3603ec370f0f358664cb6f1d0d6655d22459882e184` | 16 |
| `funds11/Isolation` | 0 | 10.48 | 4,975,420 | 0 | `6c910995ca78c33624ef236f2132205aa4f0b0188faf5836c6d9d24b30a1de87` | 45 |
| `funds12/CanonicalOffer` | 0 | 25.97 | 5,222,120 | 0 | `3100a25419fb59264bb79ffa8c8653292e49a4823fa4d906e3c588aaaba4e0e0` | 5 |
| `funds12/CpiContext` | 0 | 19.99 | 5,059,272 | 0 | `28e93bca5ad609e4d1c16ddb668a09f6648aaa53337433ac4b575b811e4448ec` | 40 |
| `funds12/VariableRedirect` | 0 | 11.97 | 5,129,672 | 0 | `6cac22eabfbc5ffb2f203f07f5881b63d354781357c49139235cd5bcb10d42d6` | 23 |
| `funds12/ComposedSoundness` | 0 | 2.28 | 4,977,716 | 0 | `b3f813c1e0324306d3deea87ad4bdef2f883990fe496b193cc95f75fc9fc8922` | 12 |
| `funds12/Step3Discharge` | 0 | 7.56 | 5,161,840 | 0 | `028841d683849d3eb9ecdf71976f80d381daf5982cb7cfe97ebb4042d8836c4c` | 7 |
| `funds12/Isolation` | 0 | 7.78 | 4,979,224 | 0 | `3be8bfa4db2883097371cc9de1c48a3580c68689cd8e4cf6a610c568f9060871` | 51 |

A comment-stripped lexical scan across all 14 `.lean` files returned zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside comments and `#print axioms` commands (**measured**). Across all 193 printed reports (149 unique declarations) in [funds11/axioms.txt](funds11/axioms.txt) and 138 printed reports (87 unique declarations) in [funds12/axioms.txt](funds12/axioms.txt), zero occurrences of `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` appear, and every printed declaration is a subset of the 74-axiom `V2-PIN-5` baseline in [joint-externals/axioms.txt](joint-externals/axioms.txt) (**measured**). Exact 74-axiom set equality (3 standard Lean axioms plus 71 pinned `V2-PIN-5` externals, including the four crate-local `AspisV2Pool.*` declarations) holds for all four new headline theorems (`V2.Funds12.v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_level`), all four post-genesis corollaries, all compatibility corollaries, and all six non-vacuity witnesses (`nonvacuity_theoremA5_V2_nondegenerate_native`, `nonvacuity_theoremB6_V2_step3_pin5`, `jointWithdrawal_no_twoSlice`, `nonvacuity_v2_theoremA5_pin5_funds12`, `nonvacuity_v2_theoremB6_pin5_adaptive_variable`, and `nonvacuity_v2_theoremB6_pin5_genesis`) (**measured**). A transitive BFS probe on the four headline theorems (`v2_theoremA5_pin5`: 19,421 nodes; `v2_theoremA5_pin5_call`: 19,097; `v2_theoremB6_pin5`: 21,334; `v2_theoremB6_pin5_level`: 21,333) confirmed that `As2iGenesis24`, `PreGenesisDeployment24`, `VerifierRoLogged24`, `PoolAccountMetaRow24`, and `NativeInitVaultReadback24` enter all four while `ProposedSliceArrayEq8Row` and all witness-only liveness rows remain excluded (**measured**).

## Where this comes from

This work lives on branch `v2-128-funds17` branched from `29c3c980f9a` (`34cf88b4c14` for the Lean proofs and receipts, followed by the documentation commit). The `AS2I` genesis derivation and post-genesis history live in [docs/v2-128/funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean), [docs/v2-128/funds11/OrderedHistory.lean](funds11/OrderedHistory.lean), and [docs/v2-128/funds11/ComposedSoundness.lean](funds11/ComposedSoundness.lean); the `AcceptedW24On` derivation, `REFINE` RO bridge, impossibility lemmas, and promoted headline theorems live in [docs/v2-128/funds12/CpiContext.lean](funds12/CpiContext.lean) and [docs/v2-128/funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean); the updated witnesses and isolation audits live in [docs/v2-128/funds11/NonVacuity.lean](funds11/NonVacuity.lean), [docs/v2-128/funds11/Isolation.lean](funds11/Isolation.lean), [docs/v2-128/funds12/Step3Discharge.lean](funds12/Step3Discharge.lean), and [docs/v2-128/funds12/Isolation.lean](funds12/Isolation.lean); and the receipts live in [docs/v2-128/funds11/runs.tsv](funds11/runs.tsv), [docs/v2-128/funds11/axioms.txt](funds11/axioms.txt), [docs/v2-128/funds12/runs.tsv](funds12/runs.tsv), and [docs/v2-128/funds12/axioms.txt](funds12/axioms.txt). No file outside `docs/v2-128` was modified, no Rust source or pin manifest changed, and no compute-unit measurement was run.
