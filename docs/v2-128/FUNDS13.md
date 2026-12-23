# Repair of `FUNDS11FIX` and `FUNDS12` findings (`FUNDS13`) on `V2-PIN-5`

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. The remaining obligations are listed in Section 7.

This note records the repairs to every blocking and structural finding in [REFEREE-FUNDS12.md](REFEREE-FUNDS12.md) on [V2-PIN-5](V2-PIN-5.md) (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`, verifier ELF `72256713`, Pool ELF `48502802`). All ten Lean modules across `docs/v2-128/funds11/` and `docs/v2-128/funds12/` compile together on one `V2-PIN-5` `LEAN_PATH` with exit code `0`, zero warnings, zero swaps, zero `sorry`, zero `native_decide`, and zero custom mathematical axioms (**measured**). Throughout this document quantities are labelled **proved** (established in Lean 4.36.0-rc2), **measured** (observed from compilation, hashing, or scripts on `BUILD_HOST`), or **estimated**.

## 1. Elimination of vacuous `hP2` and `hP2B3` premises and proof of False-freeness

In [REFEREE-FUNDS12.md](REFEREE-FUNDS12.md) Section 2.1, the referee proved (`ProbeHP2`, `poseidon2_forall_events_unsat`) that both repaired `FUNDS11FIX` non-vacuity theorems in [funds11/NonVacuity.lean](funds11/NonVacuity.lean) were vacuous because their `hP2` and `hP2B3` hypotheses universally quantified `Poseidon2OptionB3Bound` over all `events` and `offers` maps for the fixed deterministic map `modelPoseidon24Ops`. By pigeonhole on finite `Digest24`, a constant two-deposit list produces a collision with probability `1 > epsP2Coll24Real (2^96)`.

We removed both `hP2` and `hP2B3` completely without evaluating Poseidon2. For any `Q`-word 256-bit oracle tape `w : Fin Q → Fin (2^256)` (`Words Q`) and any byte-query loop `byteRun user Q [] w`, induction on `n` (`mem_byteRun_imp_exists_word`, **proved**) gives that every pair `(k, y)` recorded in `byteRun user Q [] w` satisfies `∃ i : Fin Q, w i = y`. An explicit bijection `{w : Words Q // w i = y0} × Digest ≃ Words Q` together with `Finset.card_biUnion_le` gives the symbolic union bound `mass (uniformOfFintype (Words Q)) (fun w => ∃ i : Fin Q, w i = y0) ≤ (Q : ℝ) / 2^256` (`mass_exists_word_eq_le`, **proved**, zero numeral expansion). At `Q = Qpriv = 2^96`, whenever a committed visible trace `trVis` is nonempty (`trVis ≠ []`) and always a sublist of `E.trace b`, hitting `(E.out b).1 = trVis` has mass at most `2^96 / 2^256 = 1 / 2^160` (`mass_trace_eq_le_of_nonempty`, **proved**). In [funds11/OrderedHistory.lean](funds11/OrderedHistory.lean) we proved symbolically that `1 / 2^160 ≤ epsP2Coll24Real (2^96)` (`inv_pow160_le_epsP2Coll24Real_2_96`, **proved**, standard Lean axioms only). Because an empty ledger event list can never satisfy `wins24` (`wins24_empty_false`, **proved**), any experiment whose ledger events vanish off a nonempty committed visible trace `trVis` satisfies `Poseidon2OptionB3Bound` unconditionally (`poseidon2OptionB3Bound_of_nonempty_trace`, **proved**).

To establish False-freeness of the new premise set directly, we proved `poseidon2_nonempty_trace_satisfiable` in [funds11/NonVacuity.lean](funds11/NonVacuity.lean) with zero hypotheses and only Lean's three standard axioms `[propext, Classical.choice, Quot.sound]` (**proved**): it exhibits `law = uniformOfFintype (Words Qpriv)`, a supported witness tape `w0 ∈ law.support`, and a nonempty 3-event `AS2D`/`AS2C`/`ASQ2` history `events` with `charge24 ≤ 4096` satisfying `Poseidon2OptionB3Bound law modelPoseidon24Ops events extW (2^96 - 4096) 4096` for `modelPoseidon24Ops`. Note that `poseidon2OptionB3Bound_of_nonempty_trace` produces a nonempty ledger only on the single fixed committed oracle output trace `trVis` (which has mass at most `2^-160`) and returns `events = []` on all remaining tapes, rather than producing a nonempty ledger on a constant fraction of tapes.

### Before and after: `nonvacuity_theoremA5_V2_nondegenerate_native` (`funds11/NonVacuity.lean`)

Before (`FUNDS11FIX`):

```lean
theorem nonvacuity_theoremA5_V2_nondegenerate_native
    ...
    (W : NativeThreeStepWitness ...)
    (hP2 : ∀ (E : Experiment Unit Unit Unit 1 1 Qpriv 1)
      (events : Sample Unit 1 Qpriv → List LedgerEvent24)
      (offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1)),
      Poseidon2OptionB3Bound E.law modelPoseidon24Ops events
        (fun s => derivedExtW E s (offers s)) (2 ^ 96 - 4096) 4096) : ...
```

After (`FUNDS13`):

```lean
theorem nonvacuity_theoremA5_V2_nondegenerate_native
    ...
    (W : NativeThreeStepWitness ...) : -- W.trVisNe : trVis ≠ []; zero hP2 premise
    ∃ E events offers aSample, ...
      -- concrete replayed-instruction rejection on W.ixWd plus universal rejection
```

### Before and after: `nonvacuity_theoremB6_V2_step3_pin5` (`funds11/NonVacuity.lean`)

Before (`FUNDS11FIX`):

```lean
theorem nonvacuity_theoremB6_V2_step3_pin5
    ...
    (p2Pair : Poseidon2W24Pair E0.schedule pre.depSalt)
    (hP2B3 : ∀ (F : Experiment R I V 1 1 Qpriv 2)
      (events : Sample R 1 Qpriv → List LedgerEvent24)
      (offers : Sample R 1 Qpriv → Nat → Option (Fin 2)),
      Poseidon2OptionB3Bound F.law modelPoseidon24Ops events
        (fun b => derivedExtW F b (offers b)) (2 ^ 96 - 8192) 8192) : ...
```

After (`FUNDS13`):

```lean
theorem nonvacuity_theoremB6_V2_step3_pin5
    ...
    (p2Pair : Poseidon2W24Pair E0.schedule pre.depSalt) : -- frozenTrace ≠ [] proved from frozenTrace_length; zero hP2B3
    ∃ t F events offers hPid, ...
      -- concrete replayed-instruction rejection on Step 3 `instruction` plus universal rejection
```

## 2. Rebase of `FUNDS12` onto `FUNDS11FIX` and `funds12/check.sh` fixes

We updated [funds12/CpiContext.lean](funds12/CpiContext.lean) and [funds12/ComposedSoundness.lean](funds12/ComposedSoundness.lean) from the pre-repair `OrderedNoteContext E spec ops events extW external allowance` signature to the repaired `FUNDS11FIX` signature `OrderedNoteContext E spec masterKey events offers external allowance` and `chronoFailure E spec events offers`.

### Before and after: `funds12` headline theorem signatures

Before (`FUNDS12` against pre-repair `funds11`):

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24} {external allowance : ℕ}
    (rt : PhysicalRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec ops events extW external allowance) :
    TheoremA5Result E spec ops events extW external allowance

theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {ops : HashOps24}
    {events : Sample R h Q → List LedgerEvent24}
    {extW : Sample R h Q → Nat → Option SpendWitness24} {external allowance U : ℕ}
    (rt : VisibleRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec ops events extW external allowance)
    (C : E.Coupling) {meter : Meter h m k (Live.Tape Npriv Q)}
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 E spec cpi ops events extW external allowance U
```

After (`FUNDS13`, rebased onto `FUNDS11FIX` with derived `OrderedLedgerBridge`):

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance : ℕ}
    (rt : PhysicalRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance) :
    TheoremA5Result E spec events offers external allowance

theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid} {cpi : CpiMap R h Q} {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)} {external allowance U : ℕ}
    (rt : VisibleRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance)
    (C : E.Coupling) {meter : Meter h m k (Live.Tape Npriv Q)}
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPre meter) (cr : NullifierCR meter) :
    TheoremB6Result12 E spec cpi events offers external allowance U
```

The same signature update was applied to `PhysicalRuntimeOn.chronoFailure_mass_le`, `PhysicalRuntimeOn.chronoFailure_mass_le_level`, `v2_theoremA5_pin5_of_physical`, `TheoremB6Result12`, `TheoremB6LevelResult12`, and `v2_theoremB6_pin5_level`. In [funds12/check.sh](funds12/check.sh) we fixed the broken fallback invocations (`compose/stage_funds10.py "$WORK_DIR/src" "$POOL_RAW" "$VERIFIER_RAW"` with three arguments and `compose/interfaces.py "$WORK_DIR/src"` with one argument), added `COMPOSE4_LIB` and `COMPOSE5_LIB` fallback staging, added `NonVacuity` to the `FUNDS11_LIB` fallback loop, and passed `-R "$WORK_DIR/src"` consistently.

## 3. Non-degenerate witnesses in `funds12/Step3Discharge.lean`

In [REFEREE-FUNDS12.md](REFEREE-FUNDS12.md) Section 3.4, both non-vacuity theorems in [funds12/Step3Discharge.lean](funds12/Step3Discharge.lean) used empty zero-lamport executions (`events = []`, zero deposits, zero payouts, zero double-spend rejection). We replaced both with full 3-event native SOL witnesses (`NativeThreeStepOnWitness`) executing through `AspisV2Pool.processor.process_instruction` and `processAtPhysicalW24`:

- `nonvacuity_v2_theoremA5_pin5_funds12` (**proved**): constructs `E`, `cpi`, `PhysicalRuntimeOn E (.native vaultKey) cpi` (zero `TwoSliceAgreement`), tightened `AuthenticatedHistoryW24`, and `OrderedNoteContext` with unconditional `Poseidon2OptionB3Bound` (via `poseidon2OptionB3Bound_of_nonempty_trace`, zero `hP2`); exhibits `aSample ∈ E.law.support` executing `[.deposit 1000000000, .checkpoint, .spend q]` with balances `890,880 → 1,000,890,880 → 713,890,880` lamports, `+250,000,000` nonzero payout to `recipientKey`, `+37,000,000` fee to `feeKey`, `Spent p s3 (ident q)`, concrete replayed-instruction rejection on `W.ixWd`, universal duplicate-nullifier rejection on `processor.process_instruction` and `processAtW24`, `V2.Funds12.v2_theoremA5_pin5`, and `mass (chronoFailure ...) < 2^-37`.
- `nonvacuity_v2_theoremB6_pin5_adaptive_variable` (**proved**): constructs `F` from `E0` using `adaptiveBuild E0.build trVis payOffer envOffer proofOffer`, which submits `(payOffer, envOffer, proofOffer)` on the committed visible trace `trVis` and `adaptivePay pub` on every other view (including `([], [])`, since `trVis ≠ []`), preserving `family` and `client` so `C0 : E0.Coupling` transports directly to `CF : F.Coupling`. Proves non-constancy of `transfer`, `amount`, `fee`, and `recipient` across two public challenges `p₁, p₂` on the off-trace empty view `([], [])` (while executing the fixed `payOffer` on the committed trace `trVis`), constructs `VisibleRuntimeOn F (.native vaultKey) cpi` (zero `TwoSliceAgreement`), constructs `OrderedNoteContext` with zero `hP2`/`hP2B3`, executes the same nonempty 3-event deposit/checkpoint/nonzero-payout history with `Spent p s3 (ident q)` and concrete `W.ixWd` plus universal replay rejection, and invokes both `V2.Funds12.v2_theoremB6_pin5` and `V2.Funds12.v2_theoremB6_pin5_level` directly without `E.SerialReduction`, `E.Reduction`, or `ProposedAsq2VerifierCpiRow24`.

## 4. Tightened CPI anchors and Pool-execution provenance

### 4.1 `Spl*Link24` CPI bindings (`funds11/RuntimeLinks.lean`)

We closed the structural gaps identified in [REFEREE-FUNDS12.md](REFEREE-FUNDS12.md) Section 2.2:

1. **`SplInitLink24`**: added `InitSplVaultCpiCall24 token a ix0 infos0`, binding `(ix0, infos0)` directly to `AS2I`'s `vault.initialize_account3_ix_v1` and `account_write.invoke_copy_v1 ix0 infos0 0#usize` call (or `s0 = mid0` when the vault is already `InitializedEmpty`). `SplR1_InvokeCopyOneReadback24` and `SplR3_TokenProgramPoolCpi24` now bind to `(ix0, infos0, 0#usize)` rather than unconstrained existential variables.
2. **`SplDepositLink24`**: constrained the `.SamePage _` branch to `prep = pre` (no page-creation System CPI); on `.Spl` settlement, added `DepositSplCpiCall24` (and `depositSplCpiCall24_of_settle`) binding `infosSpl` directly to `vault.exact_transfer_account_infos_v1` inside `settle_deposit_transfer_24` for `SPL-R3` and `SPL-R5`; ruled out `.Native` transfers (`False`).
3. **`SplCheckpointLink24`**: replaced the bare `prep sv.vaultKey = pre sv.vaultKey` conjunct with `prep = pre ∨ ∃ ckInfos, UnseededWritableFrameRow24 ckInfos pre prep ∧ (∀ ai ∈ ckInfos.val, ai.key = sv.vaultKey → ai.is_writable = false)`, deriving `prep sv.vaultKey = pre sv.vaultKey` inside `processAtPhysicalW24_to_processAtW24`.
4. **`SplTerminalW24Link24`**: added `TerminalVerifierCpiInfos24 a reqBytes layout ret verInfos` (together with `terminalVerifierCpiReturn24_iff_exists_infos` and `terminalVerifierCpiInfos24_unique`), binding `verInfos` directly to the 8-account slice passed to `account_write.invoke_for_return_data_v1`. Dropped the bare `prep sv.vaultKey = pre sv.vaultKey` conjunct and derived it inside `processAtPhysicalW24_to_processAtW24` from two `UnseededWritableFrameRow24` steps: `markerInfos = [payer, marker, masterAI, sysAI]` for `pre → prep0` and `verInfos` for `prep0 → prep`. In [funds11/NonVacuity.lean](funds11/NonVacuity.lean), `step3_spl_link` now binds the actual Step 3 slice `verInfos = passed s h` (`slots 10, 0, 1, 2, 7, 8, 17, 9`) and `markerInfos = [info s h 5, info s h 4, info s h 0, info s h 6]`.

### 4.2 Pool-execution provenance in `AuthenticatedHistoryW24` (`funds11/OrderedHistory.lean`)

We derived execution provenance witnesses directly from `processAtPhysicalW24` without adding new soundness axioms:

- `native_poolSpendScaleMatch_of_processAtPhysicalW24` (**proved**): derives `PoolSpendScaleMatch (p := p) (.native vaultKey) q` directly from `processAtPhysicalW24` on every native SOL spend (removing `PoolSpendScaleMatch` as an assumption on `.native` vaults).
- `load_deposit_inputs_24_extract` and `as2d_execution_of_processAtPhysicalW24` (**proved**): unfold `load_deposit_inputs_24` and `write_deposit_accounts_24_unfold_and_preserve` to expose `As2dExecution24` (the decoded `PairForestDepositW24Request`, `compute_deposit_append_w24` output, and `WriteAccountDataEffect24` of the 928-byte `inputs.next_lane_image` to `a[1]`). `AuthenticatedHistoryW24.deposit` now requires `As2dDepositLink24` anchoring `(laneId, owner, val)` to `As2dExecution24`.
- `as2c_execution_of_processAtPhysicalW24` (**proved**): unfolds `checkpoint_calls_exact` to expose `As2cExecution24` (`read_checkpoint_lanes_w24`, `encode_checkpoint_24 ck`, and `WriteAccountDataEffect24` of the 200-byte checkpoint `ckBytes` to `a[9]` and 384-byte master image to `a[0]`). `AuthenticatedHistoryW24.checkpoint` now requires `As2cCheckpointLink24` anchoring `forestGlobalRoot ... lanes` to `exec.ck.global_root`.
- `decode_and_validate_inputs_w24_ckpt_and_lane`, `asq2_execution_of_processAtPhysicalW24`, and `authorised_anchor_matches_pool_checkpoint` (**proved**): unfold `decode_and_validate_inputs_w24` and `check_inputs_identity_w24` under `AdoptedV1SdkRows24` to prove directly from `processAtPhysicalW24` that `a[0].key = q.master`, `a[1]` (`ckptAI`) is Pool-owned in `sCur` and decodes to `ckpt : PairForestCheckpoint24`, `PaymentPublic24.anchor_root req.payment = .ok ckpt.global_root` (matching `pub.anchorRoot` via `authorised_anchor_matches_pool_checkpoint`), and `lane.lane_id = req.output_lane`. `AuthenticatedHistoryW24.spend` now requires `Asq2SpendLink24` anchoring `q.master`, `laneId`, and `exec.ckpt.global_root` to `Asq2Execution24` and `cks`.

### 4.3 Proposed runtime rows (PROPOSED ONLY, unused in soundness)

Two gaps genuinely require runtime rows beyond the currently adopted V2 set. Both are defined explicitly as **PROPOSED ONLY**, are NOT used in any soundness theorem, and are mechanically confirmed absent from every headline theorem by [funds11/Isolation.lean](funds11/Isolation.lean) and [funds12/Isolation.lean](funds12/Isolation.lean):

1. `ProposedAsq2VerifierCpiRow24` (in `funds11/RuntimeLinks.lean`, carried from `FUNDS11`): attributes a succeeding `account_write::invoke_for_return_data_v1` call directly to `AspisV2.r1_pool_adapter_w24.process_w24` and `AspisV2.set_return_data_v1`. Soundness uses `DispatchLinkW24` and `AcceptedW24On` without assuming this row.
2. `ProposedNonPoolNoPoolOwnedForgeRow24` (new in `funds11/RuntimeLinks.lean`, with `proposed_nonpool_no_forge_sat_and_refutable` **proved**): `AtomPoolOwnerWriteRow24` (8 Dec 2026) preserves accounts already owned by `p`, so it does not by itself forbid a `.nonPool` transaction from transitioning an unowned account (`copied_owner ≠ p`) into a Pool-owned account (`copied_owner = p`) carrying forged `"ASPF24C3"` checkpoint bytes. Deriving checkpoint-account provenance across arbitrary `.nonPool` steps without `As2cCheckpointLink24`/`Asq2SpendLink24` would require adopting this row (recording Agave's rule that only `System::Assign` on a zeroed account can assign owner `p`) plus full Poseidon2-24 byte-level refinement of `compute_deposit_append_w24`, `read_checkpoint_lanes_w24`, and `verify_return_data_w24`. Neither is assumed in soundness.

## 5. `wireOffer` (`Classical.choose`) accounting caveat and `FUNDS11.md` fixes

As noted in [REFEREE-FUNDS12.md](REFEREE-FUNDS12.md) Section 3.3, `wireOffer` in [funds12/VariableRedirect.lean](funds12/VariableRedirect.lean) lines 892 to 899 uses `Classical.choose` to pick an accepting `(claims, order, stops)` witness satisfying `Pin3.B3.accepts T z ...`, whereas `wireBatchSteps` bills only `(Pin3.runBatch z offers).cost.total`. Accordingly, `wireAccounted E.schedule E.build meter U` assumes that the witness-extraction step inside `wireOffer` is accounted within the work budget `U` under `meter` (or replaced by a constructive parser inside `meter`); it is not proved here that `Classical.choose` has zero concrete step cost.

We also updated the three superseded theorem names in [FUNDS11.md](FUNDS11.md) (lines 119, 121, 123, 194, and 212): `inhabited_spl_processAtW24_and_physicalHistory` to `inhabited_spl_processAtPhysicalW24_step3`, `inhabited_native_sol_physicalHistory` to `inhabited_native_sol_3event_states`, and `nonvacuity_theoremA5_V2_concrete_native` to `nonvacuity_theoremA5_V2_nondegenerate_native`.

## 6. Pin check, lexical scan, compilation receipts, and `#print axioms` audit

- **Pin gate**: `bash docs/v2-128/pin_check5.sh .` passed `38/38` checks (`0` failed, **measured**).
- **Lexical scan**: a nested-comment-stripped scan across all ten `.lean` files in `docs/v2-128/funds11/` and `docs/v2-128/funds12/` found `0` occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms` commands (**measured**).
- **Sequential compilation on `BUILD_HOST`** inside `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lean -j1 -M7000 -DElab.async=false` against verified read-only `V2-PIN-5` caches (`323ccaad`, `6dd16b61`, `5b6689ea`), recorded in [funds11/runs.tsv](funds11/runs.tsv) and [funds12/runs.tsv](funds12/runs.tsv) (**measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | Axiom reports |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| `funds11/RuntimeLinks` | 0 | 21.17 | 2,853,336 | 0 | `7288f002021957a064d7bb72de41d75f96d3cd5a3142d3aa267547e3f2bc4bcf` | 22 |
| `funds11/OrderedHistory` | 0 | 44.58 | 5,203,160 | 0 | `8ed49be392120475a646a27d2a5e9feb791c2453c4381127c889023b60804b86` | 27 |
| `funds11/ComposedSoundness` | 0 | 3.23 | 4,871,084 | 0 | `16d198672f883efde1f47d49e1ec609ceb14df39c77e34ddc427ad91234b3aeb` | 7 |
| `funds11/NonVacuity` | 0 | 70.35 | 5,104,636 | 0 | `68ce99a138c0e46eeac387434fd9823622961d246303cb4125c4e89029aa8839` | 15 |
| `funds11/Isolation` | 0 | 6.40 | 4,857,324 | 0 | `3f7db8a68f0cf6bf2a4dfcf2d624a9ff54116040c831402deef47b72d9d4e025` | 16 |
| `funds12/CpiContext` | 0 | 13.49 | 4,894,376 | 0 | `4105077983de51c4be0469ec34706d77b9044df2f679aff8689b39862f9b60b0` | 15 |
| `funds12/VariableRedirect` | 0 | 6.75 | 4,945,808 | 0 | `37ea9db3bdbce5b85e73aba1d0e4e23b592f69d2e600763f59ccc8feac9edfe5` | 10 |
| `funds12/ComposedSoundness` | 0 | 1.93 | 4,842,016 | 0 | `21acbbef988df51fee990ef1c9c22edf0f707b671e9461da5c0964f87031efde` | 4 |
| `funds12/Isolation` | 0 | 6.67 | 4,856,204 | 0 | `a42b25ffa6a7f33b6c4a811ae3ab9d3368c828331dd4bdebded52e12e1f7ebf5` | 21 |
| `funds12/Step3Discharge` | 0 | 6.50 | 4,982,804 | 0 | `c0d5099a6521a89f78862d1efc9d490bf4d1475c72d47e6a48f5b55a2bdd330a` | 6 |

- **`#print axioms` summary** (verbatim transcripts in [funds11/axioms.txt](funds11/axioms.txt), 87 reports, and [funds12/axioms.txt](funds12/axioms.txt), 56 reports, **measured**):
  - `inv_pow160_le_epsP2Coll24Real_2_96`, `mem_byteRun_imp_exists_word`, `mass_exists_word_eq_le`, and `poseidon2_nonempty_trace_satisfiable`: `[propext, Classical.choice, Quot.sound]` only (3 axioms, zero external declarations).
  - `poseidon2OptionB3Bound_of_nonempty_trace`: 7 axioms (3 standard Lean axioms plus the 4 Aeneas type declarations referenced by `Experiment`).
  - `physical_custody_w24`, `native_sol_physical_custody_w24`, `legacy_spl_physical_custody_w24`, `as2d_execution_of_processAtPhysicalW24`, `as2c_execution_of_processAtPhysicalW24`, `asq2_execution_of_processAtPhysicalW24`: 83 axioms (3 standard plus 80 pinned `V2-PIN-5` Aeneas externals).
  - Every headline soundness and non-vacuity theorem (`V2.Funds11.v2_theoremA5_pin5`, `V2.Funds11.v2_theoremB6_pin5`, `V2.Funds11.v2_theoremB6_pin5_of_opening`, `V2.Funds11.NonVacuity.nonvacuity_theoremA5_V2_nondegenerate_native`, `V2.Funds11.NonVacuity.nonvacuity_theoremB6_V2_step3_pin5`, `V2.Funds12.v2_theoremA5_pin5`, `V2.Funds12.v2_theoremA5_pin5_of_physical`, `V2.Funds12.v2_theoremB6_pin5`, `V2.Funds12.v2_theoremB6_pin5_level`, `V2.Funds12.Step3Discharge.nonvacuity_v2_theoremA5_pin5_funds12`, `V2.Funds12.Step3Discharge.nonvacuity_v2_theoremB6_pin5_adaptive_variable`): 84 axioms (3 standard Lean axioms plus 81 pinned `V2-PIN-5` Aeneas externals).
  - Both isolation audits (`funds11/Isolation.lean` and `funds12/Isolation.lean`) passed with exit code `0`, confirming transitive use of `SPL-R1` through `SPL-R5` and `UnseededWritableFrameRow24` and complete exclusion of witness-only liveness modules and both proposed rows (`ProposedAsq2VerifierCpiRow24` and `ProposedNonPoolNoPoolOwnedForgeRow24`).
  - The temporary build directory on `BUILD_HOST` was deleted once receipts were collected.

## 7. Remaining obligations for the V2 target

Target not yet established for the overall Aspis V2 objective (>128-bit classical security without grinding and single-transaction verification plus pool settlement within 1,300,000 CU). Remaining obligations outside `FUNDS13`:

1. Discharging `E.Coupling` from the pinned Rust prover translation `AspisV2Prover/Funs.lean` (`6dd16b61`).
2. Discharging `JointExternalAgreement24` across the `AspisV2` and `AspisV2Pool` translations.
3. Establishing correspondence between the compiled SBF ELFs (`72256713`, `48502802`) and their Aeneas translations (`323ccaad`, `5b6689ea`).
4. Replacing `Classical.choose` in `wireOffer` with a constructive parser inside `meter` (or charging its exact step count inside `wireAccounted`).
5. Deciding whether to adopt `ProposedAsq2VerifierCpiRow24` and `ProposedNonPoolNoPoolOwnedForgeRow24` in the V2 runtime ledger, and proving full byte-level Poseidon2-24 refinement for `compute_deposit_append_w24`, `read_checkpoint_lanes_w24`, and `verify_return_data_w24`.
6. Providing a worst-case analytical compute-unit bound alongside the measured LiteSVM single-transaction figures.
