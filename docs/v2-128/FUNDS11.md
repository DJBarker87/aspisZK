# Aspis V2 End-to-End Soundness on V2-PIN-5: Physical Custody, Ordered Note History, Quantitative Option B3 Bounds, and Non-Vacuity (`funds11`)

## Status and Target Assessment

Target not yet established. In this milestone we closed parity obligations **D5**, **D6**, **D9**, and **D10** of `docs/v2-128/PARITY2.md` against `V2-PIN-5` (`docs/v2-128/V2-PIN-5.md`), building on `docs/v2-128/FUNDS9.md`, `docs/v2-128/FUNDS10.md`, `docs/v2-128/compose4/`, and `docs/v2-128/COMPOSE.md` (`COMPOSE6`). All five Lean modules in `docs/v2-128/funds11/` compiled with exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, zero custom mathematical axioms, and zero swap under `6G`/`8G` cgroup memory limits on `BUILD_HOST`. The broader 128-bit single-transaction objective remains open because several separate obligations sit outside `funds11`: discharging the running-prover distribution coupling `E.Coupling` from the compiled Rust prover, proving equivalence between the compiled SBF binaries and the Aeneas Lean translations, removing the fixed-payment restriction in the owner-extraction reduction, discharging `TwoSliceAgreement` (or narrowing `Invoked`), obtaining a worst-case analytical CU upper bound alongside the measured LiteSVM figures, and deciding whether to adopt the single proposed `ASQ2` verifier CPI attribution row identified in Section 2.

Every quantitative statement in this note is labelled as **proved** (checked by Lean 4.36.0-rc2 against `V2-PIN-5`), **measured** (observed on the pinned SBF binaries in LiteSVM or timed by `/usr/bin/time` on `BUILD_HOST`), or **estimated**.

## 1. Pinned Target and Build Verification

We verified `docs/v2-128/pin_check5.sh` on base revision `c320032ac9b950a5b01a0c7671428f6219b46f4d` before starting any proof work (**measured**: 38 passed, 0 failed). The pinned artefacts are:

| Artefact | Pin-5 identifier / SHA-256 prefix |
| --- | --- |
| Base Rust commit | `43efee80665356da7e07ca4cbb9617f7f1f01cbc` |
| Verifier Lean translation (`AspisV2/Funs.lean`) | `323ccaadd349a76a...` |
| Prover Lean translation (`AspisV2Prover/Funs.lean`) | `6dd16b61185fdb73...` |
| Pool Lean translation (`AspisV2Pool/Funs.lean`) | `5b6689ead0d7c3e7...` |
| Verifier ELF (`pin5/pin5-elf.tsv`) | `722567136051d4bf...` (1,761,064 bytes) |
| Pool ELF (`pin5/pin5-elf.tsv`) | `48502802b3051d76...` (505,272 bytes) |
| Lean toolchain | `leanprover/lean4:v4.36.0-rc2` (`b35cb10cf2ced51a...`) |

All read-only PIN-5 `.olean` caches added to `LEAN_PATH` on `BUILD_HOST` were verified for exact `Funs.lean` SHA-256 identity before compilation. New objects were compiled into an isolated workspace directory that was deleted after collecting receipts; no file in any other workspace was modified.

## 2. Physical-Runtime Links for Native SOL and Legacy SPL (D5, D6)

The pre-`funds11` composed theorem in `docs/v2-128/compose/Compose.lean` relied on `V2.Funds10.HistoryW24`, which tracked only the four width-24 Pool instructions (`AS2I`, `AS2D`, `AS2C`, `ASQ2`) without interleaved non-Pool transactions and without the legacy SPL Token vault custody invariant. In `docs/v2-128/funds11/RuntimeLinks.lean` we audited every CPI, account write, lamport transfer, and readback call across the width-24 Pool Rust source (`programs/aspis-pool/src/pair_forest_w24.rs`, `processor.rs`, `account_write.rs`) and mapped each call site to an owner-adopted runtime row.

### 2.1 Instruction-by-Instruction CPI and Readback Mapping

| V2 width-24 Pool operation | Call site | Syscall / helper | Mapped owner-adopted runtime row(s) | Status |
| --- | --- | --- | --- | --- |
| `AS2I` master, 8 lanes, native vault PDA create | `pair_forest_w24.rs:2205,2241,2290,2305,2434–2466`; `processor.rs:820–846,1101` | `invoke_signed_copy_owner_and_account_v1` | `SignedCopyOwnerAndAccountReadbackRow24` (19 Dec), `AtomPoolOwnerWriteRow24` (8 Dec), `SPL-R2` (20 Dec) | Adopted |
| `AS2I` legacy SPL vault PDA create (`space = 165 ≠ 355`) | `processor.rs:1158` | `create_or_allocate_pda_v1` | `SPL-R2` `SplR2_TokenCpiOwnerWrite24` (20 Dec) | Adopted |
| `AS2I` legacy SPL `InitializeAccount3` (tag 18) | `processor.rs:1181` | `invoke_copy_v1` (idx `0`) | `SPL-R1` `SplR1_InvokeCopyOneReadback24` (20 Dec), `SPL-R3(a)` (20 Dec) | Adopted |
| `AS2I` state writes (master, 8 lanes) | `pair_forest_w24.rs:2261,2314` | `write_account_data_v1` | `WriteAccountDataEffect24` (4/10/12 Nov) | Adopted |
| `AS2D` native fresh page create | `pair_forest_w24.rs:2919,2937`; `processor.rs:691–740` | `invoke_signed_copy_two_v1` | `SPL-R1` (20 Dec), `AtomPoolOwnerWriteRow24` (8 Dec) | Adopted |
| `AS2D` SPL fresh page create | `pair_forest_w24.rs:3054,3069`; `processor.rs:741–779` | `invoke_signed_copy_v1` | `SignedCopyCpiReadbackRow24` (13/14 Dec), `SPL-R2` (20 Dec) | Adopted |
| `AS2D` deposit transfer (native idx `0,1`; SPL idx `0,2`, `TransferChecked` tag 12) | `pair_forest_w24.rs:745–764,3174` | `invoke_copy_two_v1` | `UnsignedCopyTwoCallReadbackProposed24` (adopted **21 Dec 2026**), `SPL-R3(b)` + `SPL-R5` (20 Dec), `AtomPoolOwnerWriteRow24` (8 Dec) | Adopted |
| `AS2D` lane and root-page writes | `pair_forest_w24.rs:2957,3088,3191` | `write_account_data_v1` | `WriteAccountDataEffect24` (4/10/12 Nov), `WriteRootPageEffectLink24` | Adopted |
| `AS2C` checkpoint PDA create | `pair_forest_w24.rs:3438–3442` | `invoke_signed_copy_v1` | `SignedCopyCpiReadbackRow24` (13/14 Dec), `AtomPoolOwnerWriteRow24` (8 Dec), `SPL-R2` (20 Dec) | Adopted |
| `AS2C` checkpoint (200 B) and master (384 B) writes | `pair_forest_w24.rs:3484,3547` | `write_account_data_v1` | `WriteAccountDataEffect24` (4/10/12 Nov) | Adopted |
| `ASQ2` nullifier marker PDA create (48 B) | `pair_forest_w24.rs:1175,1350,1374` | `invoke_signed_copy_v1` | `SignedCopyCpiReadbackRow24` (13/14 Dec), `AtomPoolOwnerWriteRow24` (8 Dec), `SPL-R2` (20 Dec) | Adopted |
| `ASQ2` verifier CPI (7 read-only accounts) | `pair_forest_w24.rs:1393` | `invoke_for_return_data_v1` | `UnseededWritableFrameRow24` (4/10/12 Nov, `SOUND-LEDGER.md:2706`), `AtomPoolOwnerWriteRow24` (8 Dec); return-data attribution uses `DispatchLinkW24` (see Section 2.2) | Adopted + 1 **PROPOSED** |
| `ASQ2` native SOL withdrawal and fee settlement | `pair_forest_w24.rs:1559,1570` | `transfer_lamports_v1` | `TransferLamportsEffect24` (4/10/12 Nov) | Adopted |
| `ASQ2` legacy SPL withdrawal and fee settlement (`TransferChecked` tag 12) | `pair_forest_w24.rs:1559,1570`; `processor.rs:691–779` | `invoke_signed_copy_two_v1` (idx `0,2`) | Guarded `SignedReadback` (`SPL-R1`, 20 Dec), `SPL-R3(c)` (20 Dec), `AtomPoolOwnerWriteRow24` (8 Dec) | Adopted |
| `ASQ2` lane, root-page, and marker writes | `pair_forest_w24.rs:1801,1846` | `write_account_data_v1` | `WriteAccountDataEffect24` (4/10/12 Nov), `WriteRootPageEffectLink24` | Adopted |
| Interleaved non-Pool root instructions | Solana runtime | Any non-Pool program | `AtomPoolOwnerWriteRow24` (8 Dec), `SPL-R4` `SplR4_NonPoolSplTokenCustody24` (20 Dec), `SPL-R5` (20 Dec) | Adopted |
| Transaction fee deduction and failed-tx rollback | Agave runtime | Fee payer / rollback | `PreprocessFeePayerOwnerRow24` (13/14 Dec), `FailedTransactionRollbackRow24` (18 Nov) | Adopted |

### 2.2 Single Explicitly Marked Proposed Row

The V1 runtime ledger adopted `CpiReturnDataAttributionRow` (13 Dec 2026) and `AgaveExecutesPoolEntrypointRow` for the V1 verifier CPI. On `V2-PIN-5`, `ASQ2` invokes the width-24 verifier via `account_write.invoke_for_return_data_v1` (`pair_forest_w24.rs:1393`) passing seven read-only accounts (`master`, `checkpoint`, `lane`, `verifier`, `proof`, `registry`, `config`). We state the V2 specialisation explicitly as `V2.Funds11.ProposedAsq2VerifierCpiRow24` (via `ProposedAsq2VerifierCpiParam24`) in `docs/v2-128/funds11/RuntimeLinks.lean` and mark it **PROPOSED**:

```lean
def ProposedAsq2VerifierCpiParam24
    (invRet : solana_instruction.Instruction → Slice AI →
      Result (core.result.Result (Option (PK × alloc.vec.Vec U8)) solana_program_error.ProgramError))
    (adapterFn : PK → Slice AspisV2.solana_account_info.AccountInfo → Bytes →
      Result (core.result.Result (alloc.vec.Vec U8) AspisV2.solana_program_error.ProgramError))
    (setRet : Bytes → Result Unit)
    (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  ∀ ix infos vpk retVec,
    invRet ix infos = .ok (.Ok (some (vpk, retVec))) →
    alloc.vec.Vec.deref retVec = ret →
    ∃ verifier accounts vec,
      Slice.index_usize a layout.verifier_index = .ok verifier ∧
      verifier.key = vpk ∧
      Forwarded a layout accounts ∧
      adapterFn verifier.key accounts data = .ok (.Ok vec) ∧
      setRet (alloc.vec.Vec.deref vec) = .ok () ∧
      alloc.vec.Vec.deref vec = ret

def ProposedAsq2VerifierCpiRow24 (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes) : Prop :=
  ProposedAsq2VerifierCpiParam24
    account_write.invoke_for_return_data_v1
    AspisV2.r1_pool_adapter_w24.process_w24
    AspisV2.set_return_data_v1
    a layout data ret
```

We proved `proposed_asq2_verifier_cpi_sat_and_refutable` (satisfiable and refutable) in `RuntimeLinks.lean` and verified mechanically in `Isolation.lean` that **no headline soundness theorem references `ProposedAsq2VerifierCpiRow24`**; soundness continues to use the existing `DispatchLinkW24` link from `FUNDS10`.

### 2.3 Unified Physical Custody Theorem

In `docs/v2-128/funds11/RuntimeLinks.lean` we defined `VaultCustodySpec p` with two variants, `.native vaultKey` and `.spl token system incinerator sv initial`, and the inductive relation `PhysicalHistoryW24 p sys spec cb cl s t es` allowing arbitrary interleaving of Pool roots (`processAtW24`), non-Pool roots (`AtomPoolOwnerWriteRow24` + `SPL-R4`), Agave fee preprocessing (`PreprocessFeePayerOwnerRow24`), and failed-transaction rollbacks (`FailedTransactionRollbackRow24`). We proved:

- `physical_custody_w24` (and specialised corollaries `native_sol_physical_custody_w24` and `legacy_spl_physical_custody_w24`): across any `PhysicalHistoryW24`, the physical vault invariant is preserved (`(sAfter vaultKey).copied_owner = p` for native SOL; full 165-byte `SplVaultShape24` custody configuration for legacy SPL), vault balance satisfies the solvency inequality `cash v sInit + (es.map incoming).sum ≤ cash v sAfter + (es.map outgoing).sum` (permitting unsolicited external credits while forbidding every unauthorised debit), nullifier markers are unique and monotonically retained, and every recorded spend carries `AcceptedW24 p q`.
- `physicalHistoryW24_of_historyW24`: lifts any Pool-only `HistoryW24` into `PhysicalHistoryW24`.
- `spl_rows_jointly_satisfiable`, `spl_r2_refutable`, and `spl_r4_refutable`: establish joint satisfiability and non-trivial refutability of the legacy SPL runtime rows.

## 3. Authenticated Ordered Note History and Quantitative Option B3 Bounds (D6, D9)

In `docs/v2-128/funds11/OrderedHistory.lean` we discharged both the unordered `Inventory` assumption and the qualitative `PairLeafCR` / `PairLeafZeroPreimage` hypotheses of `FUNDS9`/`FUNDS10`.

### 3.1 Chronological UTXO Conservation and Vault Solvency

We defined `OrderedLedgerBridge ops scale es events extW` linking the physical event list `es` (executed under `PhysicalHistoryW24`) to a chronological list of Option B3 `LedgerEvent24` entries (`deposit`, `checkpoint`, `terminal`) with extracted `SpendWitness24` witnesses `extW`. Every terminal spend must reference a strictly earlier 8-lane checkpoint (`cIdx < i`) whose leaves come from strictly earlier deposits or terminal spends (`eIdx < cIdx`). Combining `physical_custody_w24` with `V2.Funds.UtxoConservation24` (`spentNotes_le_createdNotes_24`, `utxo_conservation_exact_24`, `no_unearned_payout_24`), we proved `ordered_utxo_and_vault_conservation` (with dedicated corollaries `ordered_spl_utxo_and_vault_conservation` for legacy SPL at scale `splUnitScale sv.decimals` and `ordered_native_utxo_and_vault_conservation` for native SOL at scale `NATIVE_SOL_UNIT`): outside `SeqPoseidon2Break24`, every spent note was created strictly earlier (`spentNotes24 ≤ createdNotes24`), exact UTXO conservation holds (`totalDeposited24 = totalWithdrawn24 + totalFees24 + unspentValue24`), and physical vault solvency holds (`cash v sInit + (es.map reserve).sum ≤ cash v sAfter`, ruling out any unearned physical payout).

### 3.2 Quantitative Option B3 `PairLeafCR` and `PairLeafZeroPreimage` Bounds

Under Option B3 (`V2-PIN-5`, prime `P24 = 2^31 - 1`, 10-limb digests, 14-limb capacity), `epsPairLeaf24 t` encodes the witnessed-child `PairLeafCR` + `PairLeafZeroPreimage` generic ideal-permutation upper bound `min(1, (4 * C(t, 2) + 4 * t) * p^14 / (p^24 - t))`, and `epsP2Coll24Real t` embeds the full 5-game Option B3 collision and zero-preimage bound `min(1, (13 * C(t, 2) + 11 * t) * p^14 / (p^24 - t))` (`docs/v2-128/PROOF128.md` and `docs/v2-128/SENTINEL.md` §2.2). Using symbolic bounds (`p24_pow10_lower`: `2^309 < P24^10 - 1`) without unfolding large numerals, we proved with only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

- `epsPairLeaf24_le_epsP2Coll24Real`: `epsPairLeaf24 t ≤ epsP2Coll24Real t` for all `t`.
- `epsPairLeaf24_numerical` (**proved**):
  - `epsPairLeaf24 400 < 2^-290` and `epsP2Coll24Real 400 < 2^-288`,
  - `epsPairLeaf24 (2^64) < 2^-178` and `epsP2Coll24Real (2^64) < 2^-176`,
  - `epsPairLeaf24 (2^96) < 2^-114` and `epsP2Coll24Real (2^96) < 2^-112`,
  - `epsPairLeaf24 (2^128) < 2^-50` and `epsP2Coll24Real (2^128) < 2^-48`.
- `epsP2Coll24Real_le_level` (**proved**): for every work budget `t ≤ 2^128`, both `epsPairLeaf24 t ≤ level t` and `epsP2Coll24Real t ≤ level t`, where `level t = min(1, t / 2^128)` is the standard 128-bit single-target work curve.
- `seqPoseidon2Break24_mass_le` (**proved**): reduces `mass law (SeqPoseidon2Break24 ops events extW)` to `epsP2Coll24Real (external + allowance)` via `seqPoseidon2Break24_imp_found24` under `Poseidon2OptionB3Bound`.

## 4. Non-Vacuity and Soundness Isolation (D10)

Following the owner's 16 Dec 2026 rule, witness-only completeness and liveness rows (`stackHeightLivenessRow`, `clearReturnDataLivenessRow`, `sysvarLivenessRow`) appear solely in `docs/v2-128/funds11/NonVacuity.lean` and are absent from the import closure of all soundness modules.

In `docs/v2-128/funds11/NonVacuity.lean` we proved six witness theorems:

1. `inhabited_spl_processAtPhysicalW24_step3`: runs the recorded `V2-PIN-5` Step 3 SPL withdrawal (`48502802` / `72256713`) using `stackHeightLivenessRow`, `clearReturnDataLivenessRow`, and `sysvarLivenessRow`, inhabiting `processor.process_instruction p a instruction = .ok (.Ok ())`, `processAtPhysicalW24` with derived `SplVaultShape24` preservation (zero assumed `hPres`), `PhysicalHistoryW24`, `AcceptedW24`, and the exact SPL vault balance progression `970,000 → 720,000 → 683,000`.
2. `no_poolRoot_of_stack_diverges`: proves that if `processor.runtime_stack_height_v1 = .div`, no `PhysicalHistoryW24` with any Pool root (`es ≠ []`) can exist, demonstrating why `stackHeightLivenessRow` is required for non-vacuity while absent from soundness.
3. `inhabited_native_sol_3event_states`: unconditionally constructs a concrete four-state native SOL progression (`890,880 → 1,000,890,880 → 1,000,890,880 → 713,890,880`, `+250,000,000` recipient payout, `+37,000,000` fee, `¬ Spent s0`, `Spent s3`) for any `p ≠ sys`.
4. `inhabited_orderedLedgerBridge_3event`: unconditionally constructs, for any `ops : HashOps24` (including real Poseidon2 width-24), a 3-event chronological `OrderedLedgerBridge` (`AS2D` deposit `1000` → `AS2C` 8-lane checkpoint → `ASQ2` withdrawal `250` + fee `37` + change `713`), proving `spentNotes24 ≤ createdNotes24` and `unspentValue24 = 713` outside `SeqPoseidon2Break24`.
5. `nonvacuity_theoremA5_V2_nondegenerate_native`: constructs an explicit `Experiment Unit Unit Unit 1 1 Qpriv 1` executing a nonempty 3-event native SOL history (`AS2D` deposit `+1,000,000,000` lamports, `AS2C` checkpoint, `ASQ2` payout `250,000,000` nonzero lamports + `37,000,000` fee, `Spent p s3 (ident q)`, and concrete plus universal duplicate-nullifier rejection), discharges `OrderedNoteContext` unconditionally via `poseidon2OptionB3Bound_of_nonempty_trace` (zero `hP2`), and invokes `v2_theoremA5_pin5` directly.
6. `nonvacuity_theoremB6_V2_step3_pin5`: combines the inhabited Step 3 `processAtPhysicalW24` witness with a legacy SPL `Experiment R I V 1 1 Qpriv 2`, `OrderedNoteContext` at `external + allowance = 2^96` (discharged unconditionally via `poseidon2OptionB3Bound_of_nonempty_trace` with zero `hP2B3`), `Coupling`, `SerialReduction 384`, and `GamesFor`, and invokes `v2_theoremB6_pin5` to obtain `TheoremB6Result` alongside a supported sample `a ∈ F.law.support`, `F.authorised a (withdrawal k) 1`, `0 → 970,000 → 720,000 → 683,000`, `mass starkFailure < 2^-37`, `mass chronoFailure < 2^-37`, `mass redirect < 2^-36`, `130.24`-bit privacy (`privacyLimit < dy 130`), and concrete plus universal duplicate-nullifier rejection.

In `docs/v2-128/funds11/Isolation.lean` (importing only `funds11.ComposedSoundness`), a `run_cmd` environment audit passed with exit code `0`, confirming that zero declarations in `V2.Funds11.NonVacuity`, `V2.Compose.Step3`, `V2.Compose.Step3.Capture`, `V2.Compose.Codec`, or `V2.Compose.Realisability`, zero witness-only liveness rows (`stackHeightLivenessRow`, `clearReturnDataLivenessRow`, `sysvarLivenessRow`), and zero references to `ProposedAsq2VerifierCpiRow24` enter any headline soundness theorem.

## 5. Before and After: Composed V2 Soundness Theorem

### Before (`V2.Compose.v2_composed_security_pin5` in `docs/v2-128/compose/Compose.lean`)

```lean
theorem v2_composed_security_pin5 (E : Experiment R I V h m Q k)
    (rt : E.Runtime) (C : E.Coupling) (A : E.Reduction t)
    (crypto : E.CryptoAssumptionsD1 t) : E.Security t
```

In the pre-`funds11` statement:

- `rt : E.Runtime` assumed Pool-only `HistoryW24` with no interleaved non-Pool roots and no native-SOL or legacy-SPL vault custody invariant (`AtomPoolOwnerWriteRow24`, `SPL-R1`..`SPL-R5`).
- `E.Security.conservation` asserted only an unordered `Inventory` balance equation universally quantified over qualitative `PairLeafCR seen → PairLeafZeroPreimage seen`, with no chronological anchor ordering and no quantitative Poseidon2 failure probability.
- There was no standalone unaided soundness theorem (`Theorem A5` analogue) independent of `Coupling`, `Reduction`, and `ProverRefinesModel5`.

### After (`docs/v2-128/funds11/ComposedSoundness.lean`)

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance) :
    TheoremA5Result E spec ops events extW external allowance

theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling) (A : E.SerialReduction t) (crypto : E.GamesFor A) :
    TheoremB6Result E spec ops events extW external allowance t

theorem v2_theoremB6_pin5_of_opening (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t) :
    TheoremB6Result E spec ops events extW external allowance t
```

In the restated theorems:

- `PhysicalRuntime E spec` replaces Pool-only `E.Runtime` with `PhysicalHistoryW24` parametrised over `spec : VaultCustodySpec E.pool.pid` (either `.native vaultKey` or `.spl token sys incinerator sv initial`), proving physical custody preservation (`(final vaultKey).copied_owner = pid` or `SplVaultShape24`), solvency inequality across arbitrary interleaved non-Pool roots, fee preprocessing, and rollbacks, and `physical_payout_requires_proof_w24`.
- `OrderedNoteContext` replaces unordered `Inventory` and qualitative `PairLeafCR` / `PairLeafZeroPreimage` with chronological `OrderedLedgerBridge` outside `E.starkFailure` and quantitative `Poseidon2OptionB3Bound`, proving `mass E.law (chronoFailure ...) ≤ starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)` (and `≤ starkTerm Q k + shaTerm Q + level (external + allowance)` whenever `external + allowance ≤ 2^128`), where `chronoLedgerSafe` asserts simultaneously vault-invariant preservation, strictly-earlier note provenance (`spentNotes24 ≤ createdNotes24`), exact chronological UTXO conservation, no unearned ledger payout, and physical vault solvency (`cash initial + reserve ≤ cash final`).
- `v2_theoremA5_pin5` establishes STARK soundness, quantitative chronological UTXO conservation, marker uniqueness, and physical custody without requiring `Coupling`, `Reduction`, `GamesFor`, or `ProverRefinesModel5`.
- `v2_theoremB6_pin5` and `v2_theoremB6_pin5_of_opening` add redirect resistance (`≤ starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k)`) and 130.24-bit privacy (`620900 / 10^45 < privacyLimit < 620901 / 10^45 < dy 130`). At `Q = 2^96`, `k = 1`, `external + allowance = 2^96`, `chrono_bound_q96_k1_lt` proves `starkTerm (2^96) 1 + shaTerm (2^96) + epsP2Coll24Real (2^96) < 2^-37`.

## 6. Parity Row Closure (`docs/v2-128/PARITY2.md`)

| Row | Obligation | Status | Evidence |
| --- | --- | --- | --- |
| D5 | Native SOL physical-runtime custody link on width-24 Pool instructions | Closed on `V2-PIN-5` | `funds11/RuntimeLinks.lean` (`native_sol_physical_custody_w24`), `funds11/ComposedSoundness.lean` (`PhysicalRuntime` with `.native`), `funds11/OrderedHistory.lean` (`ordered_native_utxo_and_vault_conservation`) |
| D6 | Legacy SPL physical-runtime custody link and authenticated ordered note history | Closed on `V2-PIN-5` | `funds11/RuntimeLinks.lean` (`legacy_spl_physical_custody_w24`, `SPL-R1`..`SPL-R5`, 21 Dec `AS2D` readback), `funds11/OrderedHistory.lean` (`OrderedLedgerBridge`, `ordered_spl_utxo_and_vault_conservation`) |
| D9 | Quantitative `PairLeafCR` / `PairLeafZeroPreimage` bounds from standard 128-bit Poseidon2 level | Closed on `V2-PIN-5` | `funds11/OrderedHistory.lean` (`epsPairLeaf24`, `epsP2Coll24Real`, `epsPairLeaf24_numerical`, `epsP2Coll24Real_le_level`, `seqPoseidon2Break24_mass_le`), `funds11/ComposedSoundness.lean` (`chronoFailure_mass_le`, `chronoFailure_mass_le_level`, `chrono_bound_q96_k1_lt`) |
| D10 | Inhabited `processAtPhysicalW24` step and `theoremB6_V2` non-vacuity under witness-only liveness rows | Closed on `V2-PIN-5` | `funds11/NonVacuity.lean` (`inhabited_spl_processAtPhysicalW24_step3`, `inhabited_native_sol_3event_states`, `inhabited_orderedLedgerBridge_3event`, `poseidon2_nonempty_trace_satisfiable`, `nonvacuity_theoremA5_V2_nondegenerate_native`, `nonvacuity_theoremB6_V2_step3_pin5`), `funds11/Isolation.lean` |

## 7. Compilation Receipts and `#print axioms` Audit

All five modules were compiled sequentially on `BUILD_HOST` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lake env lean -j1 -M7000 -DElab.async=false` (reproduction script: `docs/v2-128/funds11/check.sh`). Recorded receipts (`docs/v2-128/funds11/runs.tsv`, **measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | `#print axioms` reports |
| --- | --- | --- | --- | --- | --- | --- |
| `funds11/RuntimeLinks` | `0` | `1.88` | `2,767,172` | `0` | `99df73da41c1e4c90787bfdfc3d014494b29907be4b2ee1289af2336d54a80b0` | `12` |
| `funds11/OrderedHistory` | `0` | `3.80` | `4,874,840` | `0` | `0579310e2ebaace0e1082e6c31093f9a4491f6ab1389645cb631b87fbca19881` | `10` |
| `funds11/ComposedSoundness` | `0` | `3.19` | `4,869,232` | `0` | `c2b2fcbf9e396eca23a5c8b623e194aebdb283137323067af66c213097e3d352` | `7` |
| `funds11/NonVacuity` | `0` | `3.18` | `4,879,820` | `0` | `4d2f7b50a6fbb32d5ed07fe487c44393b6b2fa5d82b7fb44b1cab9b12d392a7a` | `6` |
| `funds11/Isolation` | `0` | `5.07` | `4,833,644` | `0` | `afa204fdf89e8c0cdbc61b3339c0bc8ac45b7b8bfd0c30d276a737a5b6040d9b` | `12` |

The full verbatim `#print axioms` transcript is recorded in `docs/v2-128/funds11/axioms.txt`. Summary of axiom footprints:

- Pure arithmetic and probabilistic theorems (`epsPairLeaf24_nonneg`, `epsPairLeaf24_le_epsP2Coll24Real`, `epsPairLeaf24_le_simple`, `epsP2Coll24Real_le_simple`, `epsPairLeaf24_numerical`, `epsP2Coll24Real_le_level`, `seqPoseidon2Break24_mass_le`, `chrono_bound_q96_k1_lt`): `[propext, Classical.choice, Quot.sound]` only (0 external axioms).
- Physical custody and ordered conservation theorems (`physical_custody_w24`, `native_sol_physical_custody_w24`, `legacy_spl_physical_custody_w24`, `ordered_utxo_and_vault_conservation`, `ordered_spl_utxo_and_vault_conservation`, `ordered_native_utxo_and_vault_conservation`, `physical_payout_requires_proof_w24`): `[propext, Classical.choice, Quot.sound]` plus 80 Aeneas-generated Solana SDK / Rust stdlib external declarations from `AspisV2Pool` and `AspisV2`.
- Restated end-to-end soundness and non-vacuity theorems (`chronoFailure_mass_le`, `chronoFailure_mass_le_level`, `v2_theoremA5_pin5`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_of_opening`, `nonvacuity_theoremA5_V2_nondegenerate_native`, `nonvacuity_theoremB6_V2_step3_pin5`): `[propext, Classical.choice, Quot.sound]` plus 81 Aeneas-generated Solana SDK / Rust stdlib external declarations (relative to `physical_custody_w24`, replacing the two root stdlib names `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` and `alloc.vec.Vec.into_boxed_slice` with their `AspisV2Pool.`-scoped counterparts and adding `core.str.converts.from_utf8` through `JointExternalAgreement24` and `verifier_checked`). See `docs/v2-128/FUNDS11FIX.md` and `docs/v2-128/FUNDS13.md` for the repaired theorems, non-vacuity proofs, tightened provenance links, and updated receipts.
- Zero occurrences of `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, `native_decide`, custom mathematical axioms, or the four legacy V1 adapter axioms.

## 8. Remaining Obligations Beyond `funds11`

Establishing the full V2 128-bit single-transaction security target still requires:

1. Discharging `E.Coupling` (showing the running Rust prover distribution matches `Live.runningCampaign` on `V2-PIN-5`).
2. Discharging the variable-payment owner-extraction reduction (`E.SerialReduction` / `E.Reduction` beyond fixed payment vectors).
3. Discharging `TwoSliceAgreement` (or tightening `Invoked` to carry the full account slice and program ID).
4. Establishing correspondence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas Lean translations (`323ccaad`, `5b6689ea`).
5. Deciding whether to adopt `ProposedAsq2VerifierCpiRow24` (Section 2.2) in the V2 runtime ledger to replace the `DispatchLinkW24` abstraction directly at the `invoke_for_return_data_v1` syscall boundary.
6. Providing a worst-case analytical compute-unit bound complementing the measured LiteSVM single-transaction CU figures.
