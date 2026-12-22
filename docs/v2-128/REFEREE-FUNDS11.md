# Independent referee report on Aspis V2 `FUNDS11` (`docs/v2-128/funds11/`)

Verdict: **REJECT** as a closure of parity rows D5, D6, and D10 in [PARITY2.md](PARITY2.md) on [V2-PIN-5](V2-PIN-5.md). The quantitative Poseidon2 bounds of row D9 (`epsPairLeaf24`, `epsP2Coll24Real`, `epsP2Coll24Real_le_level`, `seqPoseidon2Break24_mass_le`, and `chrono_bound_q96_k1_lt`), the non-Pool, fee-preprocessing, and rollback framing of `PhysicalHistoryW24`, and the witness-isolation audit in [Isolation.lean](funds11/Isolation.lean) all verify cleanly under Lean 4.36.0-rc2 (**proved** and **measured**). However, `nonvacuity_theoremB6_V2_step3_pin5` is provably vacuous because its `hExec` hypothesis universally quantifies the post-state `t` and contradicts `hCommit` whenever two distinct public keys exist (**proved**); `nonvacuity_theoremA5_V2_concrete_native` covers only an empty zero-lamport ledger with no payout and no double-spend rejection; `PhysicalHistoryW24.poolRoot` assumes vault-invariant preservation directly instead of deriving it from `SPL-R1`, `SPL-R2`, `SPL-R3`, `SPL-R5`, or `UnseededWritableFrameRow24`; and `OrderedLedgerBridge` assumes the physical-to-ledger event, nullifier, anchor, and extracted-witness links rather than proving them from Pool execution and verifier extraction.

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical attack-work security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging.

Throughout this report quantities are labelled **proved** (checked by Lean 4.36.0-rc2 or direct source inspection), **measured** (observed from script execution, compilation, or Lean resource accounting on `BUILD_HOST`), or **estimated**.

## 1. Pin gate, lexical scan, and clean recompilation

Before inspecting any module I ran `bash docs/v2-128/pin_check5.sh .` on branch `v2-128-funds11ref` (commit `03dd6490f97`, merging `5ef9123fd8d`). All 38 checks passed (**measured**), confirming base Rust commit `43efee80665356da7e07ca4cbb9617f7f1f01cbc`, verifier ELF `72256713` (1,761,064 bytes), Pool ELF `48502802` (505,272 bytes), `AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, and `AspisV2Pool/Funs.lean` `5b6689ea`. A nested-comment-stripped lexical scan across all five Lean files in `docs/v2-128/funds11/` found zero occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**).

To recompile the `funds11` cone in a fresh object directory without touching any existing workspace cache, I created a new scratch workspace on `BUILD_HOST`, verified that every read-only upstream cache on `LEAN_PATH` matched the pinned `V2-PIN-5` `Funs.lean` SHA-256 hashes (`323ccaad`, `6dd16b61`, `5b6689ea`), confirmed byte-identity of the staged `compose/` sources against `docs/v2-128/compose/`, and compiled the 12 prerequisite `compose/*` modules followed by all five `funds11/*` modules into the fresh `lib/` directory. Every invocation ran with `lake env lean -j1 -M7000 -DElab.async=false` inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` (**measured**).

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Axiom reports |
| --- | ---: | ---: | ---: | ---: | ---: |
| `compose/Batch` .. `compose/Inventory` (12 modules) | 0 | 22.09 (sum) | 4,864,232 | 0 | — |
| `funds11/RuntimeLinks` | 0 | 1.87 | 2,767,736 | 0 | 12 |
| `funds11/OrderedHistory` | 0 | 3.92 | 4,875,812 | 0 | 10 |
| `funds11/ComposedSoundness` | 0 | 2.62 | 4,869,032 | 0 | 7 |
| `funds11/NonVacuity` | 0 | 3.29 | 4,879,708 | 0 | 6 |
| `funds11/Isolation` | 0 | 5.38 | 4,834,120 | 0 | 12 |

All five `funds11` source SHA-256 values and all 47 `#print axioms` reports matched [funds11/runs.tsv](funds11/runs.tsv) and [funds11/axioms.txt](funds11/axioms.txt) byte-for-byte (`diff -u` exited `0`), with zero `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or `native_decide` (**measured**). The pure arithmetic theorems (`epsPairLeaf24_nonneg`, `epsPairLeaf24_le_epsP2Coll24Real`, `epsPairLeaf24_le_simple`, `epsP2Coll24Real_le_simple`, `epsPairLeaf24_numerical`, `epsP2Coll24Real_le_level`, `seqPoseidon2Break24_mass_le`, and `chrono_bound_q96_k1_lt`) depend only on `[propext, Classical.choice, Quot.sound]`. `physical_custody_w24` and its corollaries depend on those three standard axioms plus 80 Aeneas external declarations (83 total). `v2_theoremA5_pin5`, `v2_theoremB6_pin5`, and `v2_theoremB6_pin5_of_opening` share the exact same 84-axiom footprint (3 standard plus 81 externals). Relative to `physical_custody_w24`, those three headline theorems replace the two root stdlib names `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` and `alloc.vec.Vec.into_boxed_slice` with their `AspisV2Pool.`-scoped counterparts and add `core.str.converts.from_utf8` (**measured**). That differs slightly from [FUNDS11.md](FUNDS11.md) Section 7, which describes the two `AspisV2Pool` boxed-slice names as additions alongside `core.str.converts.from_utf8`.

The scratch workspace on `BUILD_HOST` was deleted after completing compilation and probes.

## 2. Full statements and premise classification for `v2_theoremA5_pin5` and `v2_theoremB6_pin5`

In [ComposedSoundness.lean](funds11/ComposedSoundness.lean) lines 364 to 424, the two headline theorems have the following Lean signatures (**proved** via `#check` on `BUILD_HOST`).

```lean
v2_theoremA5_pin5 :
  ∀ {R I V : Type} {h m Q k : ℕ} (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → ℕ → Option SpendWitness24}
    {external allowance : ℕ},
    PhysicalRuntime E spec →
    OrderedNoteContext E spec ops events extW external allowance →
    TheoremA5Result E spec ops events extW external allowance

v2_theoremB6_pin5 :
  ∀ {R I V : Type} {h m Q k t : ℕ} (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → ℕ → Option SpendWitness24}
    {external allowance : ℕ},
    PhysicalRuntime E spec →
    OrderedNoteContext E spec ops events extW external allowance →
    ∀ (C : E.Coupling) (A : E.SerialReduction t),
      E.GamesFor A →
      TheoremB6Result E spec ops events extW external allowance t
```

Unfolding `TheoremA5Result` gives four conjuncts: `mass E.law E.starkFailure ≤ starkTerm Q k + shaTerm Q`; `mass E.law (chronoFailure E spec ops events extW) ≤ starkTerm Q k + shaTerm Q + epsP2Coll24Real (external + allowance)` (where `chronoLedgerSafe` asserts `spec.invariant final`, `spentNotes24 ≤ createdNotes24`, `totalDeposited24 = totalWithdrawn24 + totalFees24 + unspentValue24`, `totalWithdrawn24 + totalFees24 ≤ totalDeposited24`, and `cash vault initial + (es.map reserve).sum ≤ cash vault final`); deterministic marker uniqueness, retention, freshness, and occupancy across `E.spends s`; and `physicalCustodyAt E spec s` (`spec.invariant final`, `cash initial + incoming ≤ cash final + outgoing`, `E.authorised` for every spend, strict-drop payout authorisation with extraction outside `E.missed`, and cross-crate `binding_24` equality). `TheoremB6Result` adds `mass E.law E.redirect ≤ starkTerm Q k + shaTerm Q + 3 * level (t + Extract10.overhead h k)` and the privacy bundle `(∀ s, (E.out s).1.Sublist (E.trace s)) ∧ Close E.observed E.simulated privacyLimit ∧ 620900 / 10^45 < privacyLimit ∧ privacyLimit < 620901 / 10^45 ∧ privacyLimit < dy 130`. Note that `v2_theoremB6_pin5_of_opening` replaces `SerialReduction t` and `GamesFor A` with `Reduction t` and `CryptoAssumptionsD1 t`, yielding the same `TheoremB6Result`.

Unfolding every hypothesis inside `PhysicalRuntime`, `OrderedNoteContext`, `Coupling`, `SerialReduction`, and `GamesFor` yields the classification below. Dates were checked directly against `origin/main:docs/end-to-end/SOUND-LEDGER.md` (lines 34, 206, 2706–2712, 2855–2859, and 3292–3296) and [REFEREE-FUNDS7.md](REFEREE-FUNDS7.md) line 3.

| Premise (unfolded) | Location | Classification | Audit notes |
| --- | --- | --- | --- |
| `AdoptedV1SdkRows24` (`systemId`, `hPoolNeSys`, `pubkeyEq`, `pubkeyBytes`, `borrowCarried`, `lamportsCarried`, `dataIsEmpty`, `accountClone`) | `PhysicalRuntime.sdk` | Adopted runtime (V1) | `pubkeyBytes` 19 Nov; `lamportsCarried` 9 Dec; `dataIsEmpty` 13 Dec; `pubkeyEq`, `borrowCarried`, `accountClone` 4/10/12 Nov class-level delegations; `systemId` and `hPoolNeSys` deployment facts. |
| `AtomPoolOwnerWriteRow24` (inside `PhysicalHistoryW24.nonPool`) | `PhysicalRuntime.history` | Adopted runtime (V1) | Adopted per-text 8 Dec 2026 (`SOUND-LEDGER.md:2710,2857`). |
| `SPL-R4` `SplR4_NonPoolSplTokenCustody24` (inside `PhysicalHistoryW24.nonPool`, `.spl` branch) | `PhysicalRuntime.history` | Adopted runtime (`SPL-R4`) | Adopted 20 Dec 2026 (`SOUND-LEDGER.md:3295`), scope `SPL3-S1` (legacy `Tokenkeg` only). |
| `PreprocessFeePayerOwnerRow24` (inside `PhysicalHistoryW24.fees`) | `PhysicalRuntime.history` | Adopted runtime (V1) | Ledger discrepancy correctly noted: 13 Dec (`SOUND-LEDGER.md:34,206`) versus 14 Dec (`SOUND-LEDGER.md:2711,2858`). |
| `FailedTransactionRollbackRow24` (inside `PhysicalHistoryW24.rollback`) | `PhysicalRuntime.history` | Adopted runtime (V1) | Adopted per-text 18 Nov 2026 (`SOUND-LEDGER.md:2710,2857`). |
| `UnsignedCopyTwoCallReadbackProposed24` (via `processAtW24_sound` on `AS2D`) | `PhysicalRuntime.history` | Adopted runtime (`AS2D`) | Owner-adopted 21 Dec 2026 (`REFEREE-FUNDS7.md:3`), scoped strictly to `AS2D` `settle_deposit_transfer_24`. |
| `SignedReadback` (via `processAtW24_sound` on `ASQ2` SPL) | `PhysicalRuntime.history` | Adopted runtime (`SPL-R1`) | Guarded arm (`SliceDistinctKeys24`, `InstructionAccountWritable24`, `ai.executable = false`); matches `SPL-R1` 20 Dec 2026. |
| `JointExternalAgreement24` (10 duplicated Pool/verifier externals) | `PhysicalRuntime.joint` | Open cross-crate obligation (explicit hypothesis) | Discharges `cross_crate_binding_24_eq`; not an owner-adopted V1 runtime row. |
| `VerifierAllocations` (3 `Vec::try_reserve_exact` sizes) | `PhysicalRuntime.alloc` | Named stdlib contract | Consumed by `verifier_checked` (`V2.Refine.Iff.verify_iff_model_recorded_pure`). |
| `PhysicalHistoryW24.poolRoot` premise `spec.invariant s → spec.invariant t` | `PhysicalRuntime.history` | **Open obligation** | Directly assumes invariant preservation across every Pool root instead of deriving it from `SPL-R1`, `SPL-R2`, `SPL-R3`, `SPL-R5`, or `UnseededWritableFrameRow24`. |
| `PhysicalRuntime.replay` (matches physical `Invoked` call to offer and logged SHA trace) | `PhysicalRuntime.replay` | **Open execution-trace link** | Does not assume `ModelAccepted` or extraction, but connects physical `Invoked` calls to `E.offer` and `E.trace`. |
| `PhysicalRuntime.vaultEq`, `valid`, `inv0` | `PhysicalRuntime` | Deployment/setup premises | Pins `E.pool.vault = spec.toVault`, `SplVaultSpecValid24`, and initial `spec.invariant`. |
| `OrderedLedgerBridge` (`incomingEq`, `outgoingEq`, `nullifierInjective`, `authenticAnchors`, `spendValid`) | `OrderedNoteContext.bridge` | **Open obligations** | Five unproved links outside `E.starkFailure`; `extW` is independent of `E.extracted` and `D1AirRelation`, and `authenticAnchors` assumes strictly earlier checkpoint provenance. |
| `OrderedNoteContext.chargeLe` | `OrderedNoteContext.chargeLe` | Open transcript bound | Asserts `charge24 (ledgerQueries24 ...) ≤ allowance` per sample. |
| `Poseidon2OptionB3Bound` | `OrderedNoteContext.poseidon2` | Standard crypto assumption | Generic ideal-permutation bound `epsP2Coll24Real (external + allowance)` for width-24 Poseidon2 Option B3 (`PROOF128.md`, `SENTINEL.md` §2.2). |
| `E.Coupling` (`honest`, `model`, `marginal`, `asks`) | `v2_theoremB6_pin5` only | **Open obligation** | Running-prover distribution coupling (`Live.runningCampaign` plus `IsRealMasked` and `CSPRNGUniform`). |
| `E.SerialReduction t` (`code`, `salt`, `cost`, `serialEq`) | `v2_theoremB6_pin5` only | **Open obligation** | Fixed-program owner/serial extraction reduction within budget `t`. |
| `E.GamesFor A` (`pre`, `prf`, `nullifier` at `level (t + overhead h k)`) | `v2_theoremB6_pin5` only | Standard crypto assumption | 128-bit single-target `level` bounds for owner preimage, `Extract10.family` PRF, and nullifier collision. |

A transitive breadth-first scan across the Lean environment (including inductive constructors) confirmed **proved** that `SplR1_InvokeCopyOneReadback24`, `SplR2_TokenCpiOwnerWrite24`, `SplR3_TokenProgramPoolCpi24`, `SplR5_RootPdaNonSigner24`, `UnseededWritableFrameRow24`, `ProposedAsq2VerifierCpiRow24`, and `ProverRefinesModel5` do not appear anywhere in `PhysicalHistoryW24`, `physical_custody_w24`, `native_sol_physical_custody_w24`, `legacy_spl_physical_custody_w24`, `ordered_utxo_and_vault_conservation`, `v2_theoremA5_pin5`, `v2_theoremB6_pin5`, or `v2_theoremB6_pin5_of_opening`. Only `SplR4_NonPoolSplTokenCustody24` from the `SPL-R1`..`SPL-R5` set enters those declarations (alongside `SignedReadback` inside `f10/Custody.lean`). Checking the generated `compose/Batch.lean` confirmed that `V2Model.NonEmptySentinel` is stripped and absent from all headline soundness theorems.

## 3. Joint satisfiability and hidden conclusions

Two structural issues show that the headline premises are not yet discharged from execution. First, `PhysicalHistoryW24.poolRoot` (`RuntimeLinks.lean:366-370`) requires the caller to supply `(spec.invariant s → spec.invariant t)` for every Pool root, so the standalone lemmas `spl_r2_preserves_shape_and_cash`, `readonly_cpi_preserves_spl_and_cash`, and `write_preserves_spl_shape` never connect to `processAtW24`. Second, `OrderedLedgerBridge` (`OrderedHistory.lean:310-332`) assumes `incomingEq`, `outgoingEq`, `nullifierInjective`, `authenticAnchors`, and `spendValid` on a separate caller-supplied `events : Sample → List LedgerEvent24` and `extW : Sample → Nat → Option SpendWitness24`. While `physical_custody_w24` genuinely derives physical `balanceLe` (`cash s + incoming ≤ cash t + outgoing`) and marker uniqueness from `processAtW24_sound`, `ordered_utxo_and_vault_conservation` derives the chronological UTXO conservation and physical solvency equation `cash sInit + reserve ≤ cash sAfter` by combining `physical_custody_w24` with `UtxoConservation24` through those assumed `OrderedLedgerBridge` fields rather than proving that the executed `AS2I`/`AS2D`/`AS2C`/`ASQ2` transactions generate authentic checkpoints and extracted `SpendWitness24` records.

The individual `OrderedLedgerBridge` structure is satisfiable for a real-shaped trace: `inhabited_orderedLedgerBridge_3event` (`NonVacuity.lean:257-372`) constructs a genuine 3-event chronological execution (`AS2D` deposit `1000 * scale` → `AS2C` 8-lane checkpoint → `ASQ2` withdrawal `250` + fee `37` + change `713`) with a proved 24-level Merkle path reaching `forestGlobalRoot`, parametric over any `ops : HashOps24`. However, it is never connected to `v2_theoremA5_pin5` or `v2_theoremB6_pin5`, and uses `sk = salt = zeroDigest24` with `assetId = 0`.

## 4. Non-vacuity, double-spend rejection, and soundness isolation

Re-running [Isolation.lean](funds11/Isolation.lean) in the fresh object directory exited `0` (5.38 s, 4,834,120 KiB peak RSS, 0 swaps, **measured**), confirming that zero declarations in `V2.Funds11.NonVacuity`, `V2.Compose.Step3`, `V2.Compose.Step3.Capture`, `V2.Compose.Codec`, or `V2.Compose.Realisability`, zero witness-only liveness rows (`stackHeightLivenessRow`, `clearReturnDataLivenessRow`, `sysvarLivenessRow`), and zero references to `ProposedAsq2VerifierCpiRow24` enter `ComposedSoundness` or any headline soundness theorem.

Inspection of the six theorems in [NonVacuity.lean](funds11/NonVacuity.lean) uncovered three concrete defects:

1. **`nonvacuity_theoremB6_V2_step3_pin5` is provably vacuous (`NonVacuity.lean:557-562`).** The theorem assumes both `hCommit : committed aSample` and `(hExec : ∀ b t, t k.vault = settled k.vault → E.run b = if committed b then ⟨s, t, [.spend (withdrawal k)]⟩ else ⟨s, s, []⟩)`. Because `t : State` is universally quantified instead of fixed to a single post-state, instantiating `hExec` at two states `t0` and `t1` that agree with `settled` at `k.vault` and differ in `copied_lamports` (`0#u64` versus `1#u64`) at `k.recipient` (distinct from `k.vault` by `keys : Matches k`) yields `t0 = t1` and therefore `False`. I proved this directly in Lean (`Funds11RefUnsat.probe_hExec_unsat` and `Funds11RefUnsat.probe_hExec_unsat_from_matches`, exit `0`, 1.57 s, 4,831,680 KiB peak RSS, 0 swaps, zero `sorryAx`, **proved**). The theorem also takes `E`, `ctx`, `C`, `A`, `crypto`, and all Step 3 witness premises as inputs rather than constructing them.
2. **`nonvacuity_theoremA5_V2_concrete_native` is degenerate (`NonVacuity.lean:426-472`).** It sets `execution := fun _ => ⟨s0, s0, []⟩` with `0` lamports and empty data, `events := fun _ => []`, `extW := fun _ _ => none`, `external = allowance = 0`, and vacuous `replay`, while leaving `sdk`, `joint`, `valloc`, `ops`, `sched`, and `bld` uninstantiated. Similarly, `inhabited_native_sol_physicalHistory` (`NonVacuity.lean:150-164`) traverses `.nonPool`, `.fees`, `.rollback`, and `.nil` only on the identity transition `s0 → s0` with `0` lamports and `es = []`.
3. **No double-spend rejection witness exists in `funds11/NonVacuity.lean`.** The only inhabited Pool root (`inhabited_spl_processAtW24_and_physicalHistory`) executes one single withdrawal (`970,000 → 720,000 → 683,000`), and `inhabited_orderedLedgerBridge_3event` executes one single spend (`ledgerNullifiers24 = [pub.nullifier]`). No theorem in `NonVacuity.lean` exercises a replay attempt or conflicting duplicate nullifier rejected by the Pool.

The soundness theorems (`physical_custody_w24` and `v2_theoremA5_pin5`) do prove `((E.spends s).map ident).Nodup`, `Keeps`, `¬ Spent initial`, and `Spent final`. The gap lies in the non-vacuity file.

## 5. `PhysicalHistoryW24` interleaving and rollback semantics

Inspecting the inductive definition of `PhysicalHistoryW24` (`RuntimeLinks.lean:362-388`) confirms (**proved**) that it genuinely permits arbitrary finite interleavings of:

- `poolRoot`: committed `AS2I`, `AS2D`, `AS2C`, and `ASQ2` Pool roots (`processAtW24`), subject to the unproven `(spec.invariant s → spec.invariant t)` premise noted in Section 2;
- `nonPool`: arbitrary state transitions satisfying `AtomPoolOwnerWriteRow24` (preserving owner and data and forbidding lamport drops on Pool-owned accounts) and, for `.spl`, `SplR4_NonPoolSplTokenCustody24` (preserving `SplVaultShape24` and forbidding token balance drops on valid legacy SPL vaults), permitting external credits to either vault type;
- `fees`: Agave fee preprocessing (`PreprocessFeePayerOwnerRow24`), altering lamports only on `sys`-owned accounts while preserving all owners and data;
- `rollback`: failed-transaction rollbacks (`FailedTransactionRollbackRow24`), altering lamports only on `sys`-owned accounts while preserving all owners and data and emitting no `Event`.

Both `fees` and `rollback` carry the guard `(spec.toVault.native = true → (s spec.toVault.key).copied_owner ≠ sys)`, which holds automatically for Pool-owned native vaults because `sdk.hPoolNeSys` guarantees `p ≠ sys`. The balance conclusion in `PhysicalFundsW24` is appropriately an inequality `cash s + incoming ≤ cash t + outgoing` so unsolicited external credits remain admissible.

## 6. Security arithmetic (`chrono_bound_q96_k1_lt`) and per-proof 128-bit reading

In [ComposedSoundness.lean](funds11/ComposedSoundness.lean) lines 448 to 476, `chrono_bound_q96_k1_lt` proves (**proved**, standard axioms only) that at `Q = Qpriv = 2^96`, `k = 1`, and `external + allowance = 2^96`:

`starkTerm (2^96) 1 + shaTerm (2^96) + epsP2Coll24Real (2^96) < 2^-37`.

Direct evaluation (**estimated** from the exact formulas in `SoundPerProof.lean` and `BoundedCollision.lean`) confirms each summand:

| Term | Formula | Magnitude at `Q = 2^96, k = 1, t = 2^96` | Per-proof / primitive reading |
| --- | --- | ---: | --- |
| `starkTerm Q k` | `Q * 2^(-668/5) + k * 2^(-267/2)` | `≈ 4.80 × 10^-12` (`2^-37.60`) + `6.49 × 10^-41` (`2^-133.50`) | Per-proof reading (`133.6` bits/query, `133.5` bits/submission); no cross-submission `J` collision term. |
| `shaTerm Q` | `(C(Q, 2) + Q(Q + 1)) / 2^256` | `≈ 8.13 × 10^-20` (`2^-63.42`, proved `< 2^-62`) | Standard 128-bit SHA-256 birthday scale (`≈ 1.5 Q^2 / 2^256`). |
| `epsP2Coll24Real t` | `min(1, (13 C(t, 2) + 11 t) p^14 / (p^24 - t))` | `≈ 1.96 × 10^-35` (`2^-115.30`, proved `< 2^-112`) | 10-limb `M31` (`≈ 309` bits); `epsP2Coll24Real (2^128) ≈ 3.61 × 10^-16` (proved `< 2^-48`), dominated by `min(1, t / 2^128)` for all `t ≤ 2^128`. |
| Total | Sum | `≈ 4.80 × 10^-12` (`2^-37.60`, proved `< 2^-37`) | Total divided by `Q = 2^96` is `≈ 2^-133.60`. |

The STARK term uses the per-proof reading without any multi-user `J` collision term, and `epsP2Coll24Real` stays far below `level t = min(1, t / 2^128)` for every `t ≤ 2^128` (`epsP2Coll24Real_le_level`). Note that `v2_theoremB6_pin5`'s `privacy` conjunct separately uses `V2.ZK3.Pin3.campaign` at fixed `Npriv = 2^20`, `Qpriv = 2^96`, giving `130.24` bits independently of the theorem's `Q` and `k` parameters.

## 7. Documentation and script discrepancies

Four additional mismatches should be fixed in the next revision of `FUNDS11`:

1. [FUNDS11.md](FUNDS11.md) Section 2.2 quotes `ProposedAsq2VerifierCpiRow24 (a : Slice AI) (req : Bytes) (verifierPid : PK) (ret : Bytes)` with a `ret.val.length = 888` conjunct, whereas [RuntimeLinks.lean](funds11/RuntimeLinks.lean) lines 231 to 236 actually define `ProposedAsq2VerifierCpiRow24 (a : Slice AI) (layout : SpendLayout24) (data ret : Bytes)` via `ProposedAsq2VerifierCpiParam24`, mapping to `AspisV2.r1_pool_adapter_w24.process_w24` and `AspisV2.set_return_data_v1` through `Forwarded` with no `888`-byte clause.
2. [FUNDS11.md](FUNDS11.md) Section 2.1 and [RuntimeLinks.lean](funds11/RuntimeLinks.lean) line 196 date `UnseededWritableFrameRow24` to `11/14 Dec 2026`, whereas `origin/main:docs/end-to-end/SOUND-LEDGER.md:2706` records the V1 CPI frame rows as `4/10/12 Nov 2026` class-level delegations.
3. [FUNDS11.md](FUNDS11.md) Section 7 misstates the difference between the 80-external and 81-external axiom sets (see Section 1 above).
4. [funds11/check.sh](funds11/check.sh) lines 38 to 39 pass two arguments to `compose/stage_funds10.py` (which requires three: `OUT_SRC POOL_RAW VERIFIER_RAW`) and two arguments to `compose/interfaces.py` (which requires one: `SRC`) whenever `COMPOSE_LIB` is unset, so the fallback staging branch fails immediately.

## 8. Remaining obligations

Moving `FUNDS11` from **REJECT** to acceptance for D5, D6, and D10 requires:

1. Fixing `hExec` in `nonvacuity_theoremB6_V2_step3_pin5` to fix a single post-state `t` (removing the vacuous universal quantifier) and constructing concrete inhabitants of `E`, `ctx`, `C`, `A`, and `crypto` where feasible rather than assuming them together.
2. Providing a non-degenerate `v2_theoremA5_pin5` witness that executes a real payout (or links `inhabited_orderedLedgerBridge_3event` to an actual `PhysicalHistoryW24` with nonzero balance) and adding a double-spend / replay rejection witness in `funds11/NonVacuity.lean`.
3. Discharging `PhysicalHistoryW24.poolRoot`'s `spec.invariant s → spec.invariant t` premise from `processAtW24` together with `SPL-R1`, `SPL-R2`, `SPL-R3`, `SPL-R5`, and `UnseededWritableFrameRow24` instead of assuming invariant preservation per step.
4. Deriving `OrderedLedgerBridge` (`incomingEq`, `outgoingEq`, `nullifierInjective`, `authenticAnchors`, and `spendValid` linked to `E.extracted` and `D1AirRelation`) from the executed Pool and verifier code rather than assuming it inside `OrderedNoteContext`.
5. Correcting the four documentation and script mismatches in Section 7 (`ProposedAsq2VerifierCpiRow24` quotation, `UnseededWritableFrameRow24` date, Section 7 axiom delta, and `funds11/check.sh` fallback arguments).

Beyond `FUNDS11`, the overall V2 128-bit single-transaction contract still requires discharging `E.Coupling` from the compiled Rust prover, removing the fixed-payment restriction in owner extraction (`E.SerialReduction` / `E.Reduction`), discharging `JointExternalAgreement24` and `TwoSliceAgreement` (or tightening `Invoked`), proving equivalence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas translations (`323ccaad`, `5b6689ea`), obtaining a worst-case analytical CU upper bound alongside measured LiteSVM figures, and deciding whether to adopt `ProposedAsq2VerifierCpiRow24` at the `ASQ2` `invoke_for_return_data_v1` boundary.

## Where this comes from

Audited on branch `v2-128-funds11ref` at commit `03dd6490f97` (merging `funds11` commit `5ef9123fd8d`). Fresh compilation of the 12 `compose/*` and five `funds11/*` modules, the byte-identical `axioms.txt` diff, the transitive Lean BFS, and `Funds11RefUnsat` executed on `BUILD_HOST` as `BUILD_USER` against verified read-only `V2-PIN-5` caches under `6G/8G` zero-swap scopes.
