# Discharge of `replayOn`, `replayVisible`, `OrderedNoteContext` residuals, and uncharged `wireOffer` (`FUNDS14`) on `V2-PIN-5`

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. The remaining obligations are listed in Section 7.

This note records the discharge of the open premises identified in [REFEREE-FUNDS13.md](REFEREE-FUNDS13.md) Section 4 and the non-blocking fixes in Section 6 on [V2-PIN-5](V2-PIN-5.md) (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`, verifier ELF `72256713`, Pool ELF `48502802`), excluding the three tracks owned elsewhere (`JointExternalAgreement24`, `E.Coupling`, and byte-level Poseidon2-24 refinement). All eleven Lean modules across `docs/v2-128/funds11/` and `docs/v2-128/funds12/` compile sequentially on one `V2-PIN-5` `LEAN_PATH` inside capped 6 GiB / 8 GiB zero-swap scopes on `BUILD_HOST` with exit code `0`, zero warnings, zero swaps, zero `sorry`, zero `native_decide`, and zero custom mathematical axioms (**measured**). Throughout this document quantities are labelled **proved** (verified in Lean 4.36.0-rc2), **measured** (observed from compilation, hashing, or scripts), or **estimated**.

## 1. Discharge of `replayOn` and `replayVisible` with bi-directional game equivalence

In [REFEREE-FUNDS13.md](REFEREE-FUNDS13.md) Section 4, both `PhysicalRuntimeOn.replayOn` and `VisibleRuntimeOn.replayVisible` remained as experiment-level harness assumptions linking each settled verifier `Call` to an offer index `i : Fin k` and asserting that the verifier's SHA-256 queries were recorded in the adversary's random-oracle trace. We discharged both fields in two stages across [funds12/CanonicalOffer.lean](funds12/CanonicalOffer.lean), [funds12/CpiContext.lean](funds12/CpiContext.lean), and [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean).

### 1.1 Canonical offer reconstruction from verifier execution

In [funds12/CanonicalOffer.lean](funds12/CanonicalOffer.lean), we proved directly from the pinned Aeneas verifier translation (`AspisV2/Funs.lean` `323ccaad`) that every verifier call accepted on a consistent random-oracle trace carries canonical payment and envelope data deterministically reconstructed from the call's own public inputs (`offerOfCall c := ⟨payOfPub c.pub, envOfPub c.pub, V2.Refine.bytes c.proof.val, [], [], []⟩`). Specifically, `canonical_offer_of_acceptedOn` (**proved**) establishes three properties from `AcceptedW24`, `InvokedOn`, `TraceConsistent tr`, and `c.recorded tr`:

1. `V2.Refine.Iff.CommonCaller c.pub (some c.slices) (payOfPub c.pub) (envOfPub c.pub)` holds by unfolding `decode_payment_24` and `decode_pair_forest_terminal_statement_24` on the canonical byte slices;
2. `V2.Refine.bytes c.proof.val = (offerOfCall c).proof` holds by reflexivity;
3. `Payment.validate (payOfPub c.pub) = some (payOfPub c.pub).toStatement` holds because `statementValid_of_recorded` extracts the M31 field bounds from the recorded verifier transcript (`V2.Refine.OnlineProof.Recorded`).

We also proved `commonCaller_publicBytes_and_nullifier_eq` (**proved**), showing that any two `(pay, env)` pairs satisfying `CommonCaller c.pub (some c.slices)` share identical `publicBytes` and identical `pay.nullifier`, and `call_unique_of_matchesOffer` (**proved**), showing that two calls accepted by the verifier that match the same offer have equal `c : Call`.

### 1.2 `replayOn`-free and `replayVisible`-free runtime interfaces

In [funds12/CpiContext.lean](funds12/CpiContext.lean), we defined two runtime interfaces that omit `replayOn` and `replayVisible` entirely:

- `AcceptedW24OnRO pid cpiKey cpiAccounts q tr` bundles `AcceptedW24On pid cpiKey cpiAccounts q` with the random-oracle execution semantics that the host SHA-256 syscall logs the verifier call's queries on `tr` (`∀ c, InvokedOn cpiKey cpiAccounts q c → c.actual → c.recorded tr`).
- `ExecutedPhysicalRuntime E spec cpi` replaces `PhysicalRuntimeOn` for unaided STARK soundness and physical custody on an arbitrary `E : Experiment`, holding `acceptedOnRO : ∀ s q, q ∈ E.spends s → AcceptedW24OnRO E.pool.pid (cpi s q).1 (cpi s q).2 q (E.trace s)` with zero `replayOn`, zero `replayVisible`, and zero reference to `E.offer`. Every settled spend determines a unique `c : Call` satisfying `authorisedCall E cpi s q c`, and `ExecutedPhysicalRuntime.sound_call` (**proved**) bounds `mass E.law (starkFailureCall E cpi) ≤ starkTerm Q k + shaTerm Q` directly from `v2_soundness_pin5`.
- `ExecutedExperiment R I V h m Q k` restates the interactive experiment so that the adversary submits optional verifier `Call` records (`submittedCalls : Public h m → View I → Fin k → Option Call`) and derives `build` by projecting each `some c` via `offerOfCall c` (falling back to `fallbackOffer` on `none`). Its runtime predicate `ExecutedVisibleRuntime G spec cpi` holds `acceptedVisibleRO` (verifier execution on the visible trace `(G.toExperiment.out s).1`) and `submittedOfSpend` (each settled spend's executed call was submitted in some slot `i : Fin k`), with zero `replayOn` and zero `replayVisible`. From these two fields alone, `ExecutedVisibleRuntime.matchesCall_and_recorded_of_spend`, `ExecutedVisibleRuntime.authorisedOn_of_spend`, `ExecutedVisibleRuntime.sound`, `ExecutedVisibleRuntime.chronoFailure_mass_le`, and `ExecutedVisibleRuntime.visible_recorded_of_authorisedOn` (**proved**) derive the full `matchesCall`, `authorisedOn`, and visible-trace recording links as theorems.

### 1.3 Bi-directional game equivalence without restricting the attacker

To prove that `ExecutedExperiment` with `ExecutedVisibleRuntime` is the exact same security game as `Experiment` with `VisibleRuntimeOn` and restricts no adversary, we proved both directions in [funds12/CpiContext.lean](funds12/CpiContext.lean) and [funds12/VariableRedirect.lean](funds12/VariableRedirect.lean):

- **Forward (`executedGame_of_visibleRuntimeOn`, `executedOfVisible_coupling`, `wireAccounted_of_offerAgree`, proved)**: given any `E : Experiment` with `rt : VisibleRuntimeOn E spec cpi` and `C : E.Coupling`, the explicit construction `G := executedOfVisible E cpi` satisfies `ExecutedVisibleRuntime G spec cpi`, preserves `law`, `observed`, `simulated`, `spends`, and `Coupling` identically (`rfl`), agrees pointwise with `E.build` on `publicBytes`, `pay.nullifier`, and `proof` for every `(pub, v, i)`, preserves `wireAlgorithm`, `wireBatchSteps`, and `wireAccounted` identically (`wireAlgorithm_eq_of_offerAgree`, `wireBatchSteps_eq_of_offerAgree`, `wireAccounted_of_offerAgree`), and satisfies the pointwise equivalence `∀ s, redirectOn G.toExperiment cpi s ↔ redirectOn E cpi s`.
- **Backward (`visibleRuntimeOn_of_executed`, proved)**: conversely, given any `G : ExecutedExperiment` with `rt : ExecutedVisibleRuntime G spec cpi`, `hAsks`, and host syscall logging `hSyscall`, `visibleRuntimeOn_of_executed` constructs `VisibleRuntimeOn G.toExperiment spec cpi` with `replayVisible` proved as a theorem.

### 1.4 Before and after: headline theorem statements (`funds12/ComposedSoundness.lean`)

Before (`FUNDS13`):

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : PhysicalRuntimeOn E spec cpi)  -- carried unproved `replayOn`
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance) :
    TheoremA5Result E spec events offers external allowance

theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : VisibleRuntimeOn E spec cpi)   -- carried unproved `replayVisible`
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U) -- used uncharged `wireOffer`
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 E spec cpi events offers external allowance U
```

After (`FUNDS14`, retaining the original signatures for compatibility and adding the `replayOn`-free / `replayVisible`-free executed-game headline theorems):

```lean
theorem v2_theoremA5_pin5_executed (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q}
    (rt : ExecutedPhysicalRuntime E spec cpi) : -- ZERO `replayOn`, ZERO `replayVisible`
    TheoremA5CallResult E spec cpi

theorem v2_theoremA5_pin5_executed_experiment (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : ExecutedVisibleRuntime G spec cpi)     -- ZERO `replayOn`, ZERO `replayVisible`
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance) :
    TheoremA5Result G.toExperiment spec events offers external allowance

theorem v2_theoremB6_pin5_executed (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)     -- ZERO `replayOn`, ZERO `replayVisible`
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U) -- constructive metered `wireRunBatch`
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 G.toExperiment spec cpi events offers external allowance U

theorem v2_theoremB6_pin5_executed_level (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)     -- ZERO `replayOn`, ZERO `replayVisible`
    (ctx : OrderedNoteContext G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U) -- constructive metered `wireRunBatch`
    (pre : OwnerNfPreLevel meter) (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 G.toExperiment spec cpi events offers external allowance U
```

## 2. `OrderedNoteContext` residuals (`funds11/OrderedHistory.lean`)

[REFEREE-FUNDS13.md](REFEREE-FUNDS13.md) Section 4 identified three residuals inside `AuthenticatedHistoryW24` and `Asq2SpendLink24`: `exec.masterAI.key = masterKey`, the SPL `PoolSpendScaleMatch` premise, and cross-transaction checkpoint provenance.

### 2.1 Discharge of `exec.masterAI.key = masterKey`

In `AspisV2Pool`, `check_inputs_identity_w24` verifies that `Pubkey.to_bytes exec.masterAI.key = .ok exec.ckpt.master` (`Asq2Execution24.masterBytesEq`). Combining that Pool check with `CheckpointProvenance24`'s `Pubkey.to_bytes masterKey = .ok exec.ckpt.master` and injectivity of `Pubkey.to_bytes` from the owner-adopted `sdk.pubkeyBytes` row proves `exec.masterAI.key = masterKey ∧ q.master = masterKey` (`asq2_master_eq_of_checkpoint_provenance`, **proved**). We removed `exec.masterAI.key = masterKey` from `Asq2SpendLink24`.

### 2.2 Discharge of SPL `PoolSpendScaleMatch`

For legacy SPL vaults (`VaultCustodySpec.spl token sys incinerator sv initial`), the Pool's `ASQ2` handler calls `vault.validate_spl_spend_accounts` and `vault.mint_decimals`, reading byte `44` of the `Tokenkeg` Mint account whose key equals the `[0..32)` mint bytes of the vault token account, and computes `splUnitScale decimals` before transferring `(withdrawal + fee) * scale` tokens. We proved `spl_poolSpendScaleMatch_of_processAtPhysicalW24` (**proved**) directly from `processAtPhysicalW24` and the state invariant `SplMintDecimalsAt24 token sv initial sCur`, which requires that `initial`'s `[0..32)` mint bytes decode to `sv.mintKey` and that in `sCur`, `sv.mintKey` is an 82-byte `token`-owned initialized Mint with `decimals = sv.decimals`. We replaced the `PoolSpendScaleMatch` premise of `AuthenticatedHistoryW24.spend` with `SplMintDecimalsAt24` (reducing to `True` for native SOL vaults).

Note that preserving `SplMintDecimalsAt24` automatically across arbitrary `.nonPool` root instructions would require a legacy `Tokenkeg` Mint-immutability row because `SPL-R4` mentions only `sv.vaultKey` and `sv.authorityKey`. We recorded `ProposedNonPoolSplMintDecimalsRow24` in [funds11/RuntimeLinks.lean](funds11/RuntimeLinks.lean) with a parametric satisfiability/refutability witness (`proposed_nonpool_spl_mint_decimals_sat_and_refutable`, **proved**), strictly as **PROPOSED** and unused in all soundness theorems.

### 2.3 Cross-transaction checkpoint provenance and `ProposedNonPoolNoPoolOwnedForgeRow24`

Cross-transaction checkpoint provenance cannot be derived from the currently adopted runtime rows. We proved this explicitly in [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) (`checkpoint_provenance_impossible_without_no_forge`, **proved**): starting from an empty checkpoint list `cks = []` and an initial state `s0` in which no account is Pool-owned, a single `.nonPool` transition `s0 → s1` satisfying every currently adopted non-Pool runtime row (`AtomPoolOwnerWriteRow24` and `SplR4_NonPoolSplTokenCustody24`) can transition a fresh account `ckptKey` from `copied_owner = sys ≠ p` to `copied_owner = p` with arbitrary valid 200-byte `"ASPF24C3"` checkpoint bytes, violating `CheckpointProvenance24 masterKey ck []`.

Because only the owner may adopt runtime rows, we stopped on this item, left `CheckpointProvenance24` as an explicit named premise inside `Asq2SpendLink24`, and proved conditional inductive preservation of `AllPoolCheckpointsAuthentic24` under the proposed row in [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) (`allPoolCheckpointsAuthentic_preserved_nonPool`, `allPoolCheckpointsAuthentic_preserved_fees`, `allPoolCheckpointsAuthentic_preserved_rollback`, `allPoolCheckpointsAuthentic_preserved_nonCkWrite`, `allPoolCheckpointsAuthentic_preserved_as2c_write`, **proved**), keeping `ProposedNonPoolNoPoolOwnedForgeRow24` transitively excluded from every headline soundness theorem (verified mechanically in [funds11/Isolation.lean](funds11/Isolation.lean) and [funds12/Isolation.lean](funds12/Isolation.lean)).

Exact proposed row text (`docs/v2-128/funds11/RuntimeLinks.lean:247-249`):

```lean
def ProposedNonPoolNoPoolOwnedForgeRow24 (p : PK) (sPre sPost : State) : Prop :=
  ∀ k : PK, (sPre k).copied_owner ≠ p → (sPost k).copied_owner = p →
    ∀ b ∈ (sPost k).copied_data.val, b = 0#u8
```

Why this reflects standard Solana behaviour: in Agave's runtime account-modification enforcement (`TransactionContext::set_owner` and `BorrowedAccount::set_data_from_slice`), only the System Program (`CreateAccount` / `Assign`) can change an account's owner from `≠ p` to `= p`, and both System instructions leave the newly assigned account's data bytes all zero (a non-zero-data account cannot have its owner reassigned by the System Program); once `owner = p`, only program `p` itself may write non-zero bytes into that account. Why it cannot be derived from adopted rows: `AtomPoolOwnerWriteRow24` (adopted 8 Dec 2026) quantifies only over accounts already owned by `p` in `sPre` (`(sPre k).copied_owner = p`), so it places no constraint on accounts whose owner changes from `≠ p` to `= p` during a non-Pool root instruction.

### 2.4 Before and after: `Asq2SpendLink24` and `AuthenticatedHistoryW24.spend`

Before (`FUNDS13`):

```lean
def Asq2SpendLink24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (masterKey : PK) (sCur sNext : State) (q : Query)
    (laneId : Fin 8) (cks : List (Fin 8 → List Digest24)) : Prop :=
  ∃ exec : Asq2Execution24 p cb cl sCur sNext q,
    exec.masterAI.key = masterKey ∧
    exec.lane.lane_id.val = laneId.val ∧
    ∃ ck ∈ cks, V2.Refine.OnlineProof.DigestM31Match exec.ckpt.global_root
      (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck)
```

with `AuthenticatedHistoryW24.spend` taking `hScale : PoolSpendScaleMatch spec q`.

After (`FUNDS14`):

```lean
def CheckpointProvenance24 (masterKey : PK)
    (ckpt : aspis_statement.pool_v1.f5w24_types.PairForestCheckpoint24)
    (cks : List (Fin 8 → List Digest24)) : Prop :=
  AspisV2Pool.solana_pubkey.Pubkey.to_bytes masterKey = .ok ckpt.master ∧
  ∃ ck ∈ cks,
    V2.Refine.OnlineProof.DigestM31Match ckpt.global_root
      (forestGlobalRoot modelPoseidon24Ops.nodeCompress zeroDigest24 ck)

def Asq2SpendLink24 (p : PK) (cb : PoolCellBytes24) (cl : PoolCellLamports24)
    (masterKey : PK) (sCur sNext : State) (q : Query)
    (laneId : Fin 8) (cks : List (Fin 8 → List Digest24)) : Prop :=
  ∃ exec : Asq2Execution24 p cb cl sCur sNext q,
    exec.lane.lane_id.val = laneId.val ∧
    CheckpointProvenance24 masterKey exec.ckpt cks
```

with `AuthenticatedHistoryW24.spend` taking `hMintDec : match spec with | .native _ => True | .spl token _ _ sv initial => SplMintDecimalsAt24 token sv initial sCur` and deriving both `exec.masterAI.key = masterKey` (`asq2_master_eq_of_checkpoint_provenance`) and `PoolSpendScaleMatch spec q` (`spl_poolSpendScaleMatch_of_processAtPhysicalW24`) internally.

## 3. Constructive, metered replacement of `wireOffer` (`funds12/VariableRedirect.lean`)

In `FUNDS13`, `wireOffer` reconstructed the row-27 retry stops `stops : V2.Refine.OnlineProof.Stops` via an uncharged `Classical.choose` step outside `CostM`. We deleted `wireOffer` completely and replaced it with a constructive, fully metered `CostM` extractor in [funds12/VariableRedirect.lean](funds12/VariableRedirect.lean):

- `f5IsExcludedM` tests membership in the verifier's excluded set on `F5` inside `CostM` (`f5IsExcludedM_val_iff`, **proved**), paying `OpCost.ofArith 15`.
- `findOutsideLoopM` scans retry counter `n = 0, 1, ..., 15` in `CostM`, hashing `st ++ [1, i, n]` against the `ByteTrie` index `fwd` and stopping at the first non-excluded sample (`findOutsideLoopM_val_eq`, `findOutsideLoopM_cost_le`, **proved**).
- `squeezeRow27WireM` and `replayRow27WireM` recover all three outside retry counters directly from `fwd` and the row-27 absorbed digest without any `stops` parameter and without `Classical.choose`.
- `replayWireTranscriptM` replays rows `0..33` using `replayRow27WireM` at row 27, matching `replayByteTranscriptM` identically on every accepted wire proof (`replayWireTranscriptM_eq_replayByteTranscriptM`, **proved**) within the exact existing budget `replayByteTranscriptCost` (`replayWireTranscriptM_cost_le`, **proved**).
- `readWireD1M` and `wireRunBatch` compose `indexByteTraceM z`, `replayWireTranscriptM`, `recoverLeavesV2M`, `decodeLeavesV3M`, and `recoverD1M` inside `CostM`. `wireBatchSteps` charges `(wireRunBatch z (b.submit v)).cost.total` for all extraction work, and `wireBatchSteps_le` (**proved**) establishes the exact upper bound `wireBatchSteps build p sw ≤ 5912 * (Qpriv + 1124 * Npriv) + 99014419355 * k`, matching `V2.Campaign.work Npriv Qpriv k U` with zero uncharged work.

## 4. Non-blocking fixes from `REFEREE-FUNDS13.md` Section 6

We resolved every non-blocking item listed in [REFEREE-FUNDS13.md](REFEREE-FUNDS13.md) Section 6:

1. **Transitive exclusion of PROPOSED rows in `funds11/Isolation.lean`**: replaced the shallow single-level `usedConstants` check with a full transitive BFS over `expr.getUsedConstants` across the Lean `Environment` for all 16 `funds11` headline soundness and conservation theorems, checking exclusion of all five PROPOSED rows (`ProposedAsq2VerifierCpiRow24`, `ProposedNonPoolNoPoolOwnedForgeRow24`, `ProposedNonPoolSplMintDecimalsRow24`, `Asq2VerifierCpiReadbackProposed24`, `ProposedReturnDataAttributionRow`). In [funds12/Isolation.lean](funds12/Isolation.lean), we extended the transitive BFS audit to all 41 `funds12` headline theorems (including all executed-game theorems and game-equivalence theorems), confirming exclusion of all five PROPOSED rows, witness-only liveness rows, `TwoSliceAgreement`, `OtherCalls`, `SerialReduction`, `Reduction`, and `GamesFor`.
2. **Stale docstring in `funds11/NonVacuity.lean`**: corrected the stale `TwoSliceAgreement` comment at `funds11/NonVacuity.lean:1937` to state that `funds12/Step3Discharge.lean` provides the `TwoSliceAgreement`-free adaptive variable-payment witness.
3. **Tightened `InitSplVaultCpiCall24` and `SplCheckpointLink24` in `funds11/RuntimeLinks.lean`**: `InitSplVaultCpiCall24` now binds `ix0.data` to the exact 33-byte `InitializeAccount3` payload (`tag = 18#u8` followed by the 32-byte `authority` key) and its `[vault, mint]` account metas, matching `AspisV2Pool/Funs.lean` `init_spl_vault_cpi_24`; `SplCheckpointLink24` now enforces `CheckpointCpiInfos24 a ckInfos`, binding the three-element CPI info slice to `[a[10], a[9], a[11]]`.
4. **`check.sh` warning against pre-V2-PIN-5 `rev/*.olean`**: added an explicit warning comment in both [funds11/check.sh](funds11/check.sh) and [funds12/check.sh](funds12/check.sh) that `VREF_PIN5/lib` (`323ccaad`) must precede `BCH_LIB` on `LEAN_PATH`, and added `funds12/CanonicalOffer` to [funds12/check.sh](funds12/check.sh).
5. **Documentation clarifications in `FUNDS13.md`**: added the two requested notes in [FUNDS13.md](FUNDS13.md) clarifying that `poseidon2OptionB3Bound_of_nonempty_trace` produces a nonempty ledger only on the single fixed committed oracle trace `trVis` (of mass at most `2^-160`) and that `nonvacuity_v2_theoremB6_pin5_adaptive_variable` retains `hPaid` and `E0.Coupling` as parametric inputs.

## 5. Non-vacuity witnesses (`funds11/NonVacuity.lean`, `funds12/Step3Discharge.lean`)

All non-vacuity witnesses remain working and compile with zero warnings and zero `sorryAx` (**measured**):

- [funds11/NonVacuity.lean](funds11/NonVacuity.lean) updates both `nonvacuity_theoremA5_V2_nondegenerate_native` and `nonvacuity_theoremB6_V2_step3_pin5` to the tightened `Asq2SpendLink24` (`CheckpointProvenance24`) and `SplMintDecimalsAt24` interfaces, instantiating `SplMintDecimalsAt24` directly from the concrete `compose5` Step 3 mint account (`decimals = 6#u8`, `is_initialized = 1#u8`, `len = 82`).
- [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean) updates all three non-vacuity witnesses (`nonvacuity_v2_theoremA5_pin5_funds12`, `nonvacuity_v2_theoremB6_pin5_funds12`, and `nonvacuity_v2_theoremB6_pin5_adaptive_variable`) to the tightened `Asq2SpendLink24` and constructive metered `wireAccounted` interfaces. In addition, `nonvacuity_v2_theoremB6_pin5_adaptive_variable` now explicitly instantiates the `replayOn`-free and `replayVisible`-free executed-game headline theorems `v2_theoremA5_pin5_executed`, `v2_theoremB6_pin5_executed`, and `v2_theoremB6_pin5_executed_level` on `executedOfVisible F cpi`, transferring `CF`, `hPaid`, and `ctx` through `executedGame_of_visibleRuntimeOn`, `executedOfVisible_coupling`, and `wireAccounted_of_offerAgree`.

## 6. Compilation receipts, lexical audit, and `#print axioms` (`V2-PIN-5`)

All eleven modules were compiled sequentially on `BUILD_HOST` in fresh `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` scopes using Lean `v4.36.0-rc2` (`lean -j1 -M7000 -DElab.async=false`) on one `V2-PIN-5` `LEAN_PATH`. Full receipts are saved in [funds11/runs.tsv](funds11/runs.tsv), [funds11/axioms.txt](funds11/axioms.txt), [funds12/runs.tsv](funds12/runs.tsv), and [funds12/axioms.txt](funds12/axioms.txt).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 (prefix) | `#print axioms` reports |
|---|---:|---:|---:|---:|---|---:|
| `funds11/RuntimeLinks` | 0 | 21.63 | 2,886,104 | 0 | `00d46cfb7b2174aa` | 23 |
| `funds11/OrderedHistory` | 0 | 43.86 | 5,373,448 | 0 | `04c8ffd5d9ad6d9a` | 36 |
| `funds11/ComposedSoundness` | 0 | 2.74 | 4,962,024 | 0 | `16d198672f883efd` | 7 |
| `funds11/NonVacuity` | 0 | 77.23 | 5,188,712 | 0 | `91aebf55f5341224` | 15 |
| `funds11/Isolation` | 0 | 9.39 | 4,942,628 | 0 | `26a80ff9218b6c68` | 16 |
| `funds12/CanonicalOffer` | 0 | 29.88 | 5,189,172 | 0 | `b573aed936e23f61` | 5 |
| `funds12/CpiContext` | 0 | 17.75 | 5,018,900 | 0 | `82a9163a6143b85a` | 28 |
| `funds12/VariableRedirect` | 0 | 11.40 | 5,100,840 | 0 | `a442c6eb42f74d8e` | 23 |
| `funds12/ComposedSoundness` | 0 | 2.01 | 4,943,772 | 0 | `565591b2edc73527` | 8 |
| `funds12/Isolation` | 0 | 6.94 | 4,956,296 | 0 | `114c49369abbaa17` | 41 |
| `funds12/Step3Discharge` | 0 | 7.53 | 5,100,196 | 0 | `52a036212e0e518e` | 6 |

Total wall time across all eleven modules was 230.36 s, peak RSS was 5,373,448 KiB (5.12 GiB), swap count was 0 on every module, and compiler warning/error/`sorryAx` count across all 208 `#print axioms` reports was 0 (**measured**). A nested-comment-stripped lexical scan over all eleven `.lean` files found zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` (**measured**). Every `#print axioms` report across [funds11/axioms.txt](funds11/axioms.txt) (97 reports, 86 distinct axioms) and [funds12/axioms.txt](funds12/axioms.txt) (111 reports, 84 distinct axioms) depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and pinned `V2-PIN-5` Aeneas external declarations (**measured**).

## 7. Remaining obligations

The overall V2 objective remains open pending:

1. `JointExternalAgreement24` (separate cross-crate Aeneas external agreement track);
2. `E.Coupling` (client-proof track);
3. byte-level refinement of `AspisV2Pool` Poseidon2-24 into `modelPoseidon24Ops` (separate Poseidon2 refinement track);
4. owner review and potential adoption of `ProposedNonPoolNoPoolOwnedForgeRow24` (and, if cross-transaction preservation of `SplMintDecimalsAt24` is to be automated across `.nonPool` steps, `ProposedNonPoolSplMintDecimalsRow24`), which are left as explicit named premises and excluded from headline soundness unless adopted by the owner;
5. standard cryptographic assumptions (`OwnerNfPre` / `OwnerNfPreLevel`, `NullifierCR` / `NullifierCRLevel`, `Poseidon2OptionB3Bound`) and the work-accounting premise `wireAccounted` for a concrete adversary `meter`;
6. on-chain build, CU, and LiteSVM negative-test gates outside this formal-proof track.
