# Replay-free headline soundness on unified V2-PIN-5 externals

I merged the unified-externals and Pool Poseidon2-24 refinement work into the replay-free soundness branch on [V2-PIN-5](V2-PIN-5.md), removed every remaining use of the cross-crate external-agreement premise, discharged cross-transaction checkpoint provenance and SPL mint-decimals preservation from two runtime rows adopted on 23 December 2026, and promoted the replay-free executed-game theorems to the headline statements `v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_level` in [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean). All eight `funds11` modules and all six `funds12` modules compiled sequentially in fresh isolated 6 GiB / 8 GiB zero-swap scopes on `BUILD_HOST` with exit code `0`, zero warnings, zero swaps, and the exact 74-axiom unified `V2-PIN-5` footprint (**measured**).

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. The remaining open obligations are recorded in Section 4.

Throughout this note, results are labelled **proved** (verified by Lean 4.36.0-rc2 on the pinned Aeneas translations) or **measured** (observed from compilation, hashing, and script checks).

## 1. Merge onto unified externals and removal of `JointExternalAgreement24`

Merging `archive/128-bit` brought two upstream advances onto the replay-free soundness branch. First, cross-translation external unification merges the shared Rust and Solana SDK declarations across `AspisV2`, `AspisV2Prover`, and `AspisV2Pool`, so cross-crate external agreement holds by reflexivity and reduces the global axiom footprint of every headline theorem from 84 to 74 axioms (three standard Lean axioms plus 71 pinned `V2-PIN-5` externals, of which four remain crate-local `AspisV2Pool.*` declarations). Second, Pool Poseidon2-24 refinement tightens the deposit link (`As2dDepositLink24`) to carry the Pool's asset identifier and deterministic deposit salt and tightens the checkpoint link (`As2cCheckpointLink24`) to bind the eight physical lane accounts (`CheckpointLanesRootMatch24`) rather than assuming an abstract global-root equality.

I combined both changes in [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) and deleted the `joint` field from `ExecutedPhysicalRuntime` and `ExecutedVisibleRuntime` in [funds12/CpiContext.lean](funds12/CpiContext.lean), as well as the `rt.joint` argument in [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean). Cross-crate `binding_24` equality (`cross_crate_binding_24_eq`) now follows directly from `V2.Funds10.binding_24_eq_verifier` with zero cross-crate external-agreement premises (**proved**). A lexical scan over `funds11` and `funds12` confirms zero remaining references to `JointExternalAgreement24` (**measured**).

## 2. Adoption of the two 23 December 2026 runtime rows

Two faithful Solana and legacy SPL Token runtime rows were adopted on 23 December 2026 under the owner's standing authority for faithful runtime behaviour. Both rows are encoded as named `Prop` hypotheses inside the runtime and history structures in [funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean) rather than global Lean axioms, so they add zero axioms to `#print axioms`.

1. **`NonPoolNoPoolOwnedForgeRow24`** (renamed from `ProposedNonPoolNoPoolOwnedForgeRow24`, V2 counterpart of V1 G3): when a non-Pool root instruction or CPI transitions an account from non-Pool-owned to Pool-owned, every byte of the account's data is zero (`0#u8`). Because the Solana runtime forbids any program other than an account's owner from writing nonzero bytes, and System `CreateAccount` or `Assign` can only assign ownership of a zero-filled account, a non-Pool step cannot forge a 200-byte `"ASPF24C3"` checkpoint account.
2. **`NonPoolSplMintDecimalsRow24`** (renamed from `ProposedNonPoolSplMintDecimalsRow24`): once an 82-byte legacy SPL Token (`Tokenkeg`) Mint account is initialized (`copied_owner = token`, `copied_data[45] = 1#u8`), no non-Pool root instruction or `Tokenkeg` CPI alters its owner, length, initialized flag, or byte `44` (`decimals`).

In [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean), I used `NonPoolNoPoolOwnedForgeRow24` to prove an inductive state invariant `AllPoolCheckpointsAuthentic24 p masterKey cks st` asserting that every Pool-owned account in `st` whose bytes decode via `PairForestCheckpoint24.decode` satisfies `CheckpointProvenance24 masterKey ck cks` (**proved**). At genesis, `AuthenticatedHistoryW24.nil` takes `NoPoolCheckpointsAt24 p sInit`, stating that no Pool-owned account starts out holding a valid checkpoint. I proved preservation of `AllPoolCheckpointsAuthentic24` across every history constructor (**proved**):

- **Non-Pool root steps, fee preprocessing, and rollbacks**: an already Pool-owned account keeps its data by `AtomPoolOwnerWriteRow24` (or the fee and rollback rows), while any newly Pool-owned account is all-zero by `NonPoolNoPoolOwnedForgeRow24` and fails `PairForestCheckpoint24.decode` because byte `0` must equal `'A'` (`65#u8`).
- **`AS2I` initialization and `AS2D` / `ASQ2` state writes**: master, lane, and nullifier-marker writes target accounts whose lengths differ from 200 bytes (`928`, `48`, or `> 200`), and root-page writes either write header magic byte `3 = '2'` (`50#u8 ≠ 70#u8 = 'F'` in `"ASPF24C3"`) or append at offset `≥ 64` inside a 5,184-byte page (or zero-initialized account).
- **`AS2C` checkpoint creation**: `decode_encode_checkpoint_24_master_and_root` proves that decoding the 200 bytes written by `encode_checkpoint_24` recovers `ck.master` and `ck.global_root`, while `as2c_checkpoint_link_global_root_matches` connects `ck.global_root` to the model forest root of the newly appended checkpoint lanes.

For SPL vaults, `VaultCustodySpec.invariant` now pairs `SplVaultShape24` with `SplMintDecimalsAt24`, and `PhysicalHistoryW24` preserves `SplMintDecimalsAt24` across every Pool step (by `UnseededWritableFrameRow24` and `NonPoolSplMintDecimalsRow24` on CPI phases, and non-mint account writes on Pool writes), every non-Pool root step (by `NonPoolSplMintDecimalsRow24`), and every fee or rollback step (**proved**). Consequently, both `CheckpointProvenance24` and the per-spend `SplMintDecimalsAt24` premise are removed from `Asq2SpendLink24` and `AuthenticatedHistoryW24.spend`, and derived automatically inside `authBridgeInv_of_authenticated` (**proved**).

Both `funds11/Isolation.lean` and `funds12/Isolation.lean` were updated to move `NonPoolNoPoolOwnedForgeRow24` and `NonPoolSplMintDecimalsRow24` from the excluded list to the required-adopted list and passed their transitive dependency checks, confirming that both rows enter `v2_theoremB6_pin5` while `ProposedAsq2VerifierCpiRow24` and all witness-only liveness rows remain excluded (**measured**).

## 3. Before and after: headline theorem statements

In [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean), the replay-free executed-game theorems (`ExecutedVisibleRuntime` and `ExecutedPhysicalRuntime`) are now the headline `v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_level`. The older `PhysicalRuntimeOn`, `VisibleRuntimeOn`, and `PhysicalRuntime` theorems remain only as compatibility corollaries (`v2_theoremA5_pin5_compat`, `v2_theoremA5_pin5_of_physical`, `v2_theoremB6_pin5_compat`, and `v2_theoremB6_pin5_level_compat`).

### Before (`FUNDS13` / `FUNDS14` primary names)

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : PhysicalRuntimeOn E spec cpi)  -- carried replayOn; JointExternalAgreement24 pre-JOINT
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance) :
    -- ctx carried CheckpointProvenance24 in Asq2SpendLink24 and SplMintDecimalsAt24 per spend
    TheoremA5Result E spec events offers external allowance

theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : VisibleRuntimeOn E spec cpi)   -- carried replayVisible
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 E spec cpi events offers external allowance U
```

### After (`FUNDS15` headline theorems)

```lean
theorem v2_theoremA5_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : ExecutedVisibleRuntime G spec cpi)     -- replay-free, no JointExternalAgreement24
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance) :
    -- CheckpointProvenance24 and SplMintDecimalsAt24 derived via 23 Dec adopted rows
    TheoremA5Result G.toExperiment spec events offers external allowance

theorem v2_theoremA5_pin5_call (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedPhysicalRuntime E spec cpi) :  -- replay-free, call-level on any Experiment
    TheoremA5CallResult E spec cpi

theorem v2_theoremB6_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)     -- replay-free, no JointExternalAgreement24
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 G.toExperiment spec cpi events offers external allowance U

theorem v2_theoremB6_pin5_level (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)     -- replay-free, 128-bit work-curve form
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 G.toExperiment spec cpi events offers external allowance U
```

## 4. Complete premise table for the headline theorems

The table below classifies every premise and structural component entering `V2.Funds12.v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_level` into five categories: **derived** (proved as a theorem from pinned translations and adopted rows), **adopted row** (faithful Solana, SPL Token, or Rust SDK behaviour adopted under standing authority), **explicit named premise** (hypotheses passed directly into a theorem that are not runtime rows, including `VerifierAllocations` under the 19 December 2026 allocation policy), **named standard crypto assumption** (explicit cryptographic hardness or random-oracle assumption), or **open** (remaining obligation before an unconditional end-to-end V2 release claim).

| Premise / obligation | Scope | Category | Status and location |
| --- | --- | --- | --- |
| `JointExternalAgreement24` and `JointSha256Agreement` | A5, B6 | **derived** | Proved by `rfl` on unified `V2-PIN-5` externals; removed from all `funds11`/`funds12` interfaces (`funds10/Joint.lean`). |
| `replayOn`, `replayVisible`, `TwoSliceAgreement`, `OtherCalls` | A5, B6 | **derived** | Eliminated by `canonical_offer_of_acceptedOn` and `ExecutedVisibleRuntime`; game equivalence proved in `funds12/CpiContext.lean`. |
| `exec.masterAI.key = masterKey` | A5, B6 | **derived** | Proved in `asq2_master_eq_of_checkpoint_provenance` (`funds11/OrderedHistory.lean`). |
| `PoolSpendScaleMatch` (native SOL and legacy SPL) | A5, B6 | **derived** | Proved in `spl_poolSpendScaleMatch_of_processAtPhysicalW24` (`funds11/OrderedHistory.lean`). |
| `CheckpointProvenance24` (cross-tx checkpoint authenticity) | A5, B6 | **derived** | Proved inductively via `AllPoolCheckpointsAuthentic24` from genesis `NoPoolCheckpointsAt24` and adopted `NonPoolNoPoolOwnedForgeRow24` (`funds11/OrderedHistory.lean`). |
| `SplMintDecimalsAt24` preservation across history | A5, B6 | **derived** | Bundled into `VaultCustodySpec.invariant` and preserved inductively via adopted `NonPoolSplMintDecimalsRow24` (`funds11/RuntimeLinks.lean`). |
| Pool Poseidon2-24 deposit, checkpoint, and `PAIR_EMPTY_ROOTS_24` refinement | A5, B6 | **derived** | Proved in `funds11/EmptyRoots24.lean`, `funds11/Poseidon24Ref.lean`, `funds11/PoolOpsRef.lean`, and `funds11/OrderedHistory.lean`. |
| Constructive metered `wireRunBatch` (replacing uncharged `wireOffer`) | B6 | **derived** | Proved in `funds12/VariableRedirect.lean` (`wireOffer` uses explicit `decodePayment24` inside `wireRunBatch`). |
| `AdoptedV1SdkRows24` (`borrowCarried`, `pubkeyEq`, `pubkeyBytes`, `accountClone`, `writeData`, `transferLamports`, `StdBoxArrayFromVec8Preserve24`) | A5, B6 | **adopted row** | V1 standing rows adopted 4/10/12 Nov 2026 (plus `StdBoxArrayFromVec8Preserve24` on 19 Dec 2026), retargeted in `funds11/RuntimeLinks.lean`. |
| `AtomPoolOwnerWriteRow24`, `PreprocessFeePayerOwnerRow24`, `FailedTransactionRollbackRow24` | A5, B6 | **adopted row** | Adopted 8 Dec 2026 (Pool owner write), 13/14 Dec 2026 (fee preprocessing), and 18 Nov 2026 (rollback) (`funds11/RuntimeLinks.lean`). |
| `SPL-R1`..`SPL-R5` and `UnseededWritableFrameRow24` | A5, B6 | **adopted row** | `SPL-R1`..`SPL-R5` owner-adopted 20 Dec 2026; `UnseededWritableFrameRow24` adopted 4/10/12 Nov 2026 (`funds11/RuntimeLinks.lean`). |
| `NonPoolNoPoolOwnedForgeRow24` and `NonPoolSplMintDecimalsRow24` | A5, B6 | **adopted row** | Adopted 23 Dec 2026 (`funds11/RuntimeLinks.lean`), bundled as `Prop` fields (zero added axioms). |
| `VerifierAllocations` | A5, B6 | **explicit named premise** | Rust allocator non-OOM premise at 120, 64, and 60 quintics (`refine/rev/RevFormat.lean:109-112`, 19 Dec 2026 allocation policy). |
| `vaultEq`, `valid`, `inv0`, and `NoPoolCheckpointsAt24` | A5, B6 | **explicit named premise** | Experiment-to-spec binding and genesis initial-state preconditions for the Pool (`funds11/OrderedHistory.lean`, `funds12/CpiContext.lean`). |
| `AcceptedW24OnRO` / `acceptedVisibleRO` and `submittedOfSpend` | A5, B6 | **explicit named premise** | Execution-trace RO-logging boundary (`AcceptedW24OnRO` / `acceptedVisibleRO`) and adversary `k`-slot submission (`submittedOfSpend`) (`funds12/CpiContext.lean:655-658,847-852`). |
| `hAsks` | A5 (explicit); B6 (via `C.asks`) | **explicit named premise** | Visible-trace sublist hypothesis `∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s)` (`funds12/ComposedSoundness.lean:145`). |
| `chargeLe` | A5, B6 | **explicit named premise** | Transcript query-count bound `≤ allowance` inside `OrderedNoteContext` (`funds11/ComposedSoundness.lean:215-217`). |
| `wireAccounted` | B6 | **explicit named premise** | Adversary work-accounting bound `U` on `meter` in the security game (`funds12/VariableRedirect.lean:1762`). |
| 71 pinned `V2-PIN-5` Rust/Solana external axioms (incl. 4 crate-local `AspisV2Pool.*`) | A5, B6 | **toolchain / external boundary** | Unified external boundary (`joint-externals/axioms.txt`, exact 74-axiom set with 3 standard Lean axioms). |
| `Poseidon2OptionB3Bound` | A5, B6 | **named standard crypto assumption** | Collision and zero-preimage bound for Poseidon2-24 compression and Option B3 pair leaves (`funds11/OrderedHistory.lean`). |
| `OwnerNfPre` / `OwnerNfPreLevel` and `NullifierCR` / `NullifierCRLevel` | B6 | **named standard crypto assumption** | Standard Poseidon2-24 owner-key/nullifier preimage and collision resistance (`funds12/VariableRedirect.lean`). |
| SHA-256 random-oracle model (`starkTerm Q k + shaTerm Q`) | A5, B6 | **named standard crypto assumption** | Fiat-Shamir Circle STARK soundness in the random-oracle model (`V2.Sound`). |
| `CheckpointLanesRootMatch24` cross-tx lane persistence across non-Pool steps | A5, B6 | **open** | `As2cCheckpointLink24` currently links the 8 lane accounts at `AS2C` entry to `lanes`; proving that those 928-byte lane images persist across interleaved non-Pool steps from prior `AS2D`/`ASQ2` writes remains open. |
| Unconditional `ASQ2` verifier CPI return-data attribution (`verify_return_data_w24_preserves_frontier`) | A5, B6 | **open** | Connecting `invoke_for_return_data_v1` output bytes directly to the verifier afterstate remains open (`ProposedAsq2VerifierCpiRow24` remains un-adopted and excluded). |
| Prover-to-privacy coupling (`G.toExperiment.Coupling`) | B6 | **open** | Discharging the honest-user distribution coupling from `AspisV2Prover/Funs.lean` (`6dd16b61`) remains open on the separate client-proof track. |
| Binary-to-translation correspondence and analytical CU ceiling | V2 release | **open** | Proving equivalence between the SBF v3 ELFs (`72256713`, `48502802`) and their Aeneas translations (`323ccaad`, `5b6689ea`), and establishing an analytical worst-case CU ceiling alongside the measured LiteSVM figures, remain open. |

## 5. Non-vacuity witnesses satisfying the adopted rows

All non-vacuity witnesses in [funds11/NonVacuity.lean](funds11/NonVacuity.lean) and [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean) were updated to satisfy both newly adopted rows and recompiled cleanly (**proved**). Scope of the witnesses: the native-SOL three-step history (`NativeThreeStepWitness` and `NativeThreeStepOnWitness`) and the SPL prefix `Step12Prefix` are assumed witness structures with the payout branch conditional on one named hypothesis backed by the signed devnet and LiteSVM payouts (owner decision 18 December 2026, same scope as V1); only the SPL Step 3 withdrawal is replayed from captured bytes.

- **Concrete Step 3 SPL capture (`funds11/NonVacuity.lean`)**: `step3_initial_mint_decimals` proves `SplMintDecimalsAt24` at `initial s`; `step3_noForge_prep` proves `NonPoolNoPoolOwnedForgeRow24` across `initial s → prepared s` (slot `4` receives 48 zero bytes from `zeroData 48#usize`, slot `5` remains system-owned, and all other slots are unchanged); `step3_noForge_mid` and `step3_noForge_paidOut` prove `NonPoolNoPoolOwnedForgeRow24` across the withdrawal and fee SPL legs (only SPL Token-owned slots change); `step3_mintDec_mid` and `step3_mintDec_paidOut` prove `NonPoolSplMintDecimalsRow24` across both SPL legs (mint slot `11` is untouched). Because `CheckpointProvenance24` and `SplMintDecimalsAt24` are now derived internally, `Step12Prefix` drops `qTMintDec`, `withdrawalAnchor`, and the `DigestM31Match` field of `transferMatch`, while adding `noCk0`, `stepNonPoolNoForge`, `stepNonPoolMintDec`, and `exec.mAI.key = (keys s).master`.
- **Native SOL 3-event witnesses (`funds11/NonVacuity.lean` and `funds12/Step3Discharge.lean`)**: `NativeThreeStepWitness` and `NativeThreeStepOnWitness` replace the legacy link predicates with `NativeDepositLink24`, `NativeCheckpointLink24`, and `NativeTerminalW24Link24` (requiring `NonPoolNoPoolOwnedForgeRow24` on every pre-write CPI phase), add `noCk0` and `exec.mAI.key = masterKey`, and drop the `DigestM31Match` field from `wdMatch`. In [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean), `nonvacuity_v2_theoremB6_pin5_adaptive_variable` directly instantiates the promoted headline theorems `V2.Funds12.v2_theoremA5_pin5_call`, `V2.Funds12.v2_theoremB6_pin5`, and `V2.Funds12.v2_theoremB6_pin5_level` (as well as the compatibility corollaries).

## 6. Recompilation and `#print axioms` receipts on `V2-PIN-5`

After `docs/v2-128/pin_check5.sh` passed all 38 checks (**measured**), I compiled all 122 unified-externals prerequisite modules and then recompiled all eight `funds11` modules and all six `funds12` modules sequentially in a fresh scratch object directory on `BUILD_HOST`, each as a single Lean process (`lean -j1 -M7000 -DElab.async=false`) inside its own `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scope (**measured**). Every module exited `0` with `0` swaps and `0` warnings; the scratch directory on `BUILD_HOST` was deleted after fetching the receipts.

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | Axiom reports |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| `funds11/EmptyRoots24` | 0 | 58.57 | 5,003,980 | 0 | `daae53fa4ec6a9ef0efb06398518ae556fcffbf25e26f22a3e899d1fd25fa84c` | 3 |
| `funds11/Poseidon24Ref` | 0 | 30.24 | 5,810,596 | 0 | `4eea9be2f16b9e24381fb46b9a167f8f615855691f577345f1e30e41395344fc` | 10 |
| `funds11/RuntimeLinks` | 0 | 24.95 | 2,920,024 | 0 | `04d34d1359ac9f5a71ce12e5e2172afd1fbe8b555b5aca1452b97513dded33ff` | 27 |
| `funds11/PoolOpsRef` | 0 | 4.62 | 4,770,420 | 0 | `2ad3ae81a0564ed2665eef5e3de3a5de06338189f079bfbdbfa6694a14586979` | 13 |
| `funds11/OrderedHistory` | 0 | 71.09 | 5,611,448 | 0 | `b7a9e4d2ff96b85577cfed05907a822830c8a14ad251b2096ea874bb18dfaced` | 42 |
| `funds11/ComposedSoundness` | 0 | 3.03 | 4,980,168 | 0 | `0f723269486474f8069fd7fb84e09e9b99d76f6016fd8ace191834a5e56e9807` | 7 |
| `funds11/NonVacuity` | 0 | 93.79 | 5,210,444 | 0 | `37c8739e28f26b39fce558ea0cbaba422cf3bfa74e8869638a901c8feb1ec717` | 15 |
| `funds11/Isolation` | 0 | 8.77 | 4,965,232 | 0 | `62ca03e6f046245610dc4c639fbfe619ae23872387d19053bcc4a3610cfb6d04` | 34 |
| `funds12/CanonicalOffer` | 0 | 24.95 | 5,212,156 | 0 | `3100a25419fb59264bb79ffa8c8653292e49a4823fa4d906e3c588aaaba4e0e0` | 5 |
| `funds12/CpiContext` | 0 | 14.71 | 5,038,656 | 0 | `f95a0ec3ab1b5ef68f4e7dce5910e575f8949e6abe39e53e2a7ce810a3df5074` | 28 |
| `funds12/VariableRedirect` | 0 | 12.37 | 5,121,504 | 0 | `a442c6eb42f74d8e7d05f56ddb5d0437e1eb5dc159ea320484e6540f89577310` | 23 |
| `funds12/ComposedSoundness` | 0 | 2.11 | 4,964,628 | 0 | `d07de6db7cccd9bb8c9d0243b8572e4461d8d3f25bfcf00e21f75769f692a4a6` | 8 |
| `funds12/Isolation` | 0 | 7.50 | 4,976,140 | 0 | `8a3d5290f3daf7b757b410b1af3120ce08d6d041addc6f7984460634d15ae44a` | 41 |
| `funds12/Step3Discharge` | 0 | 6.90 | 5,126,060 | 0 | `65704af29da1b6f44a603e387f2e445ec6ebc58ee6c619f951223420df1bc06e` | 6 |

Across all 117 printed entries in [funds11/axioms.txt](funds11/axioms.txt) and 70 printed entries in [funds12/axioms.txt](funds12/axioms.txt), zero occurrences of `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` appear (**measured**). Comparing `#print axioms` against the baseline 74-axiom set in [joint-externals/axioms.txt](joint-externals/axioms.txt) gives exact set equality (zero added axioms, zero removed axioms, four crate-local `AspisV2Pool.*` declarations) for `V2.Funds11.v2_theoremA5_pin5`, `V2.Funds11.v2_theoremB6_pin5`, `V2.Funds11.v2_theoremB6_pin5_of_opening`, `V2.Funds12.v2_theoremA5_pin5`, `V2.Funds12.v2_theoremA5_pin5_call`, `V2.Funds12.v2_theoremB6_pin5`, `V2.Funds12.v2_theoremB6_pin5_level`, all four compatibility corollaries, and all four non-vacuity witnesses (**measured**).

## Where this comes from

This work lives on branch `v2-128-funds14` merging `archive/128-bit` (`a823939b973`) onto `FUNDS14` (`f663f710399`). The headline theorem statements are in [docs/v2-128/funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean), the adopted runtime rows and cross-transaction proofs are in [docs/v2-128/funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean) and [docs/v2-128/funds11/OrderedHistory.lean](funds11/OrderedHistory.lean), and the full compilation and axiom receipts are in [docs/v2-128/funds11/runs.tsv](funds11/runs.tsv), [docs/v2-128/funds11/axioms.txt](funds11/axioms.txt), [docs/v2-128/funds12/runs.tsv](funds12/runs.tsv), and [docs/v2-128/funds12/axioms.txt](funds12/axioms.txt). No file outside `docs/v2-128` was modified, no Rust source or pin manifest changed, and no compute-unit measurement was run.
