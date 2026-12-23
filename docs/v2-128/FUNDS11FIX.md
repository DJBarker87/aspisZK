# Aspis V2 `FUNDS11` Repair on `V2-PIN-5`: Derived Vault Custody, Authenticated Ordered Note History, and Constructed Non-Vacuity (`funds11fix`)

## Status and Target Assessment

Target not yet established for the overall Aspis V2 objective of more than 128 bits of classical security without grinding, together with proof verification and pool settlement in one Solana transaction within 1,300,000 compute units after proof staging. In this revision I repaired every finding raised in [REFEREE-FUNDS11.md](REFEREE-FUNDS11.md) against [V2-PIN-5](V2-PIN-5.md) across all five Lean modules in `docs/v2-128/funds11/`, [FUNDS11.md](FUNDS11.md), and [funds11/check.sh](funds11/check.sh). Every module compiled cleanly in a fresh object directory on `BUILD_HOST` under `6G`/`8G` zero-swap cgroup limits with exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, and zero custom axioms (**measured**). The remaining obligations beyond `funds11fix` are discharging the running-prover distribution coupling `E.Coupling` from the compiled Rust prover, discharging the variable-payment owner-extraction reduction and `TwoSliceAgreement` (handled concurrently on a separate branch), discharging `JointExternalAgreement24`, proving equivalence between the compiled SBF ELFs (`72256713`, `48502802`) and the Aeneas Lean translations (`323ccaad`, `5b6689ea`), deciding whether to adopt `ProposedAsq2VerifierCpiRow24` at the `ASQ2` `invoke_for_return_data_v1` boundary, and providing a worst-case analytical compute-unit bound alongside the measured LiteSVM figures.

Throughout this note, every quantitative claim is labelled **proved** (checked by Lean 4.36.0-rc2 against `V2-PIN-5`), **measured** (observed from script execution, `/usr/bin/time`, or Lean axiom auditing on `BUILD_HOST`), or **estimated**.

## 1. Summary of Repairs

Each of the five findings from [REFEREE-FUNDS11.md](REFEREE-FUNDS11.md) has been resolved directly in Lean and verified on `V2-PIN-5` (`AspisV2/Funs.lean` `323ccaad`, `AspisV2Prover/Funs.lean` `6dd16b61`, `AspisV2Pool/Funs.lean` `5b6689ea`, verifier ELF `72256713`, Pool ELF `48502802`).

1. **Eliminated vacuity in `nonvacuity_theoremB6_V2_step3_pin5` and constructed the witness objects (`funds11/NonVacuity.lean`).** The earlier statement took a universally quantified `hExec : ∀ b t, t k.vault = settled k.vault → E.run b = ...` that contradicted `hCommit`, and it assumed `E`, `ctx`, `C`, `A`, `crypto`, and the Step 3 witnesses. The repaired theorem fixes the single concrete Step 3 post-state `t` constructed by `inhabited_spl_processAtPhysicalW24_step3`, drops both `hExec` and `hPres`, and constructs the two-offer `Experiment` `F` (from genesis `pre.s0` through Step 1 deposit, Step 2 transfer, an `SPL-R4` non-Pool credit, and the Step 3 withdrawal at `t`), `CF : F.Coupling`, `A : F.SerialReduction 384` (from `literalConst2 key` and `literal2 pre.depSalt salt`), `crypto : F.GamesFor A` (from `Poseidon2W24Pair`), `rt : PhysicalRuntime F spec`, and `ctx : OrderedNoteContext F spec ...` with a proved symbolic `charge24` upper bound of `8192`. It then invokes `v2_theoremB6_pin5` directly and proves that any duplicate-nullifier `ASQ2` replay against `t` is rejected by `processor.process_instruction` (**proved**).
2. **Constructed a non-degenerate `v2_theoremA5_pin5` witness with a real deposit, nonzero payout, and duplicate-nullifier rejection (`funds11/NonVacuity.lean`).** The earlier witness used an empty zero-lamport trace with no payout and no double-spend check. The repaired theorem `nonvacuity_theoremA5_V2_nondegenerate_native` executes a three-event native SOL history through the translated Pool entrypoint (`processor.process_instruction` and `processAtPhysicalW24`): an `AS2D` deposit of `1,000,000,000` lamports (`890,880 → 1,000,890,880`), an `AS2C` checkpoint, and an `ASQ2` withdrawal paying `250,000,000` nonzero lamports to `recipientKey` plus `37,000,000` lamports fee (`1,000,890,880 → 713,890,880`). It constructs `E`, `rt`, `AuthenticatedHistoryW24`, `chargeLe ≤ 4096`, and `ctx`, invokes `v2_theoremA5_pin5` directly, and proves both `processor.process_instruction p aReplay ixReplay ≠ .ok (.Ok ())` and `¬ processAtW24 p ⟨vaultKey, true⟩ cb cl s3 s4 (.spend qReplay)` for every duplicate-nullifier replay against post-spend state `s3` (**proved**). In addition, `inhabited_native_sol_3event_states` unconditionally inhabits the four concrete physical states with `¬ Spent p s0` and `Spent p s3`.
3. **Derived vault-invariant preservation in `PhysicalHistoryW24.poolRoot` from owner-adopted rows and translated Pool code (`funds11/RuntimeLinks.lean`).** The earlier `PhysicalHistoryW24.poolRoot` constructor assumed `(spec.invariant s → spec.invariant t)`. We replaced its step relation with `processAtPhysicalW24`, which executes `processAtW24` directly for native SOL and executes `processor.process_instruction` governed by owner-adopted `SPL-R1` (`SplR1_InvokeCopyOneReadback24` and guarded `SignedReadback`), `SPL-R2` (`SplR2_TokenCpiOwnerWrite24`), `SPL-R3` (`SplR3_TokenProgramPoolCpi24`, parametrised by `authoritySigned` and CPI `infos`), `SPL-R5` (`SplR5_RootPdaNonSigner24`), `UnseededWritableFrameRow24`, and `WriteAccountDataEffect24` for legacy SPL. We proved `native_processAtW24_preserves_owner` directly from the translated Pool code and `processAtPhysicalW24_preserves_invariant` from those adopted rows, eliminating the assumed invariant-preservation premise from `PhysicalHistoryW24` and `PhysicalRuntime.ofNativeRuntime` (**proved**). A transitive breadth-first environment audit in `funds11/Isolation.lean` now confirms that all six adopted rows (`SPL-R1` through `SPL-R5` and `UnseededWritableFrameRow24`) appear in the transitive dependency closure of `v2_theoremB6_pin5`, while zero witness-only liveness rows and zero references to `ProposedAsq2VerifierCpiRow24` enter `ComposedSoundness` (**proved**).
4. **Derived all five `OrderedLedgerBridge` fields from Pool execution and verifier extraction (`funds11/OrderedHistory.lean`, `funds11/ComposedSoundness.lean`).** Rather than accepting a caller-supplied `OrderedLedgerBridge`, `ops`, or `extW` inside `OrderedNoteContext`, we proved cross-crate payment decoding agreement (`decode_digest24_canonical_pool_eq_verifier`, `pool_verifier_payment_decode_agree`, `pool_verifier_request_payment_agree`), translated Pool payout scaling (`plan_custody_transfers_w24_payout_eq`, `payout_and_nullifier_of_authorised`, `serial_eq_of_authorised_nullifier_eq`), and STARK witness extraction (`spendRelation_of_extracted` from `E.extracted`, `D1AirRelation`, and `V2Model.Bridge.readRows_valid`). Using `AuthenticatedHistoryW24`, `orderedLedgerBridge_of_authenticated` proves `incomingEq`, `outgoingEq`, `nullifierInjective`, `authenticAnchors`, and `spendValid` for `V2Model.modelPoseidon24Ops` and `derivedExtW E s (offers s)`, and `chronoFailure_mass_le` derives `OrderedLedgerBridge` internally (**proved**).
5. **Fixed all four documentation and script mismatches.** We corrected the `ProposedAsq2VerifierCpiRow24` quotation in [FUNDS11.md](FUNDS11.md) Section 2.2 to match `RuntimeLinks.lean` (via `ProposedAsq2VerifierCpiParam24`, removing the non-existent `888`-byte conjunct), corrected the adoption date of `UnseededWritableFrameRow24` in [FUNDS11.md](FUNDS11.md) Section 2.1 and `RuntimeLinks.lean` to `4/10/12 Nov 2026` (`SOUND-LEDGER.md:2706`), corrected the Section 7 axiom delta description in [FUNDS11.md](FUNDS11.md) (replacing the two root stdlib boxed-slice names with their `AspisV2Pool.` counterparts and adding `core.str.converts.from_utf8`), and fixed the fallback staging invocations in [funds11/check.sh](funds11/check.sh) (`stage_funds10.py` takes `OUT_SRC POOL_RAW VERIFIER_RAW`, `interfaces.py` takes `OUT_SRC`, and fallback staging covers `compose/Blocks`, `compose4`, and `compose5`).

## 2. Before and After Statements for Every Changed Theorem and Structure

### 2.1 `PhysicalHistoryW24.poolRoot` (`funds11/RuntimeLinks.lean`)

**Before:**

```lean
inductive PhysicalHistoryW24 (p sys : PK) (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    State → State → List Event → Prop where
  | poolRoot {s t u e es} :
      processAtW24 p spec.toVault cb cl s t e →
      (spec.invariant s → spec.invariant t) →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u (e :: es)
```

**After:**

```lean
inductive PhysicalHistoryW24 (p sys : PK) (spec : VaultCustodySpec p)
    (cb : PoolCellBytes24) (cl : PoolCellLamports24) :
    State → State → List Event → Prop where
  | poolRoot {s t u e es} :
      processAtPhysicalW24 p sys spec cb cl s t e →
      PhysicalHistoryW24 p sys spec cb cl t u es →
      PhysicalHistoryW24 p sys spec cb cl s u (e :: es)
```

The invariant-preservation step is now proved as `processAtPhysicalW24_preserves_invariant` from `native_processAtW24_preserves_owner` (native SOL) and `SplInitLink24` / `SplDepositLink24` / `SplCheckpointLink24` / `SplTerminalW24Link24` using `SPL-R1`, `SPL-R2`, `SPL-R3`, `SPL-R5`, `UnseededWritableFrameRow24`, and `WriteAccountDataEffect24` (legacy SPL).

### 2.2 `PhysicalRuntime.ofRuntime` → `PhysicalRuntime.ofNativeRuntime` (`funds11/ComposedSoundness.lean`)

**Before:**

```lean
theorem PhysicalRuntime.ofRuntime {E : Experiment R I V h m Q k}
    {spec : VaultCustodySpec E.pool.pid}
    (rt : E.Runtime)
    (hVault : E.pool.vault = spec.toVault)
    (hValid : spec.valid)
    (hInv0 : ∀ s, spec.invariant (E.run s).initial)
    (hPres : ∀ s' t' e,
      processAtW24 E.pool.pid spec.toVault E.pool.cb E.pool.cl s' t' e →
      spec.invariant s' → spec.invariant t') :
    PhysicalRuntime E spec
```

**After:**

```lean
theorem PhysicalRuntime.ofNativeRuntime {E : Experiment R I V h m Q k}
    {vaultKey : PK}
    (rt : E.Runtime)
    (hVault : E.pool.vault = ⟨vaultKey, true⟩)
    (hInv0 : ∀ s, ((E.run s).initial vaultKey).copied_owner = E.pool.pid) :
    PhysicalRuntime E (.native vaultKey)
```

### 2.3 `OrderedNoteContext`, `chronoLedgerSafe`, and `chronoFailure` (`funds11/ComposedSoundness.lean`)

**Before:**

```lean
structure OrderedNoteContext (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (ops : HashOps24)
    (events : Sample R h Q → List LedgerEvent24)
    (extW : Sample R h Q → Nat → Option SpendWitness24)
    (external allowance : ℕ) : Prop where
  bridge : ∀ s, ¬ E.starkFailure s →
    OrderedLedgerBridge ops spec.unitScale (E.run s).events (events s) (extW s)
  chargeLe : ∀ s, charge24 (ledgerQueries24 ops (events s) (extW s)) ≤ allowance
  poseidon2 : Poseidon2OptionB3Bound E.law ops events extW external allowance
```

**After:**

```lean
structure OrderedNoteContext (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (masterKey : PK)
    (events : Sample R h Q → List LedgerEvent24)
    (offers : Sample R h Q → Nat → Option (Fin k))
    (external allowance : ℕ) : Prop where
  authHistory : ∀ s, ∃ lanes cks,
    AuthenticatedHistoryW24 E spec masterKey s (E.run s).initial (E.run s).final
      lanes cks (E.run s).events (events s) (offers s)
  chargeLe : ∀ s,
    charge24 (ledgerQueries24 modelPoseidon24Ops (events s) (derivedExtW E s (offers s))) ≤
      allowance
  poseidon2 : Poseidon2OptionB3Bound E.law modelPoseidon24Ops events
    (fun s => derivedExtW E s (offers s)) external allowance
```

Correspondingly, `chronoLedgerSafe` and `chronoFailure` drop the free `ops` and `extW` parameters and pin them to `V2Model.modelPoseidon24Ops` and `derivedExtW E s (offers s)`.

### 2.4 Headline Soundness Theorems (`funds11/ComposedSoundness.lean`)

**Before:**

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

**After:**

```lean
theorem v2_theoremA5_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance) :
    TheoremA5Result E spec events offers external allowance

theorem v2_theoremB6_pin5 (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance)
    (C : E.Coupling) (A : E.SerialReduction t) (crypto : E.GamesFor A) :
    TheoremB6Result E spec events offers external allowance t

theorem v2_theoremB6_pin5_of_opening (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext E spec masterKey events offers external allowance)
    (C : E.Coupling) (A : E.Reduction t) (crypto : E.CryptoAssumptionsD1 t) :
    TheoremB6Result E spec events offers external allowance t
```

### 2.5 Step 3 SPL Physical Witness (`funds11/NonVacuity.lean`)

**Before (`inhabited_spl_processAtW24_and_physicalHistory`):** took an explicit `(hPres : ∀ s' t', s' k.vault = s k.vault → t' k.vault = settled k.vault → SplVaultShape24 ... s' → SplVaultShape24 ... t')` hypothesis and produced `processAtW24`.

**After (`inhabited_spl_processAtPhysicalW24_step3`):**

```lean
theorem inhabited_spl_processAtPhysicalW24_step3
    {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb clk rent}
    (s : PoolPubkeyBytesRow) (h : Handles cb cl)
    {incinerator : PK} (hInc : keyAt s 14 ≠ incinerator)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (clock : sysvarLivenessRow clk rent)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s) (len : x.len = some 48#usize)
    (run : adapter s h) (o : Operations s h) :
    ∃ t,
      processor.process_instruction (pk s program) (inputs s h) instruction = .ok (.Ok ()) ∧
      processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
        cb cl (initial s) t (.spend (withdrawal (keys s))) ∧
      PhysicalHistoryW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator)
        cb cl (initial s) t [.spend (withdrawal (keys s))] ∧
      (step3CustodySpec s incinerator).invariant t ∧
      AcceptedW24 (pk s program) (withdrawal (keys s)) ∧
      cash ⟨(keys s).vault, false⟩ (initial s) = 970000 ∧
      cash ⟨(keys s).vault, false⟩ (physical s (middle s)) = 720000 ∧
      cash ⟨(keys s).vault, false⟩ t = 683000
```

### 2.6 Non-Degenerate `v2_theoremA5_pin5` Witness (`funds11/NonVacuity.lean`)

**Before (`nonvacuity_theoremA5_V2_concrete_native`):** constructed `execution := fun _ => ⟨s0, s0, []⟩` with zero lamports, `events := fun _ => []`, `extW := fun _ _ => none`, and no double-spend rejection.

**After (`nonvacuity_theoremA5_V2_nondegenerate_native`):**

```lean
theorem nonvacuity_theoremA5_V2_nondegenerate_native
    {p sys vaultKey recipientKey feeKey masterKey : PK}
    {cb : PoolCellBytes24} {rb : PoolRefBytes24} {cl : PoolCellLamports24}
    {clk : solana_clock.Clock} {rent : solana_rent.Rent}
    {s0 s1 s2 s3 : State} {q : Query}
    {payOffer : V2.Sound.IOP.Payment.Public}
    {envOffer : V2.Sound.RO.Exchange.Strict.Run.Envelope}
    {proofOffer : V2.Sound.RO.Exchange.Bytes}
    {trFull trVis : V2.Sound.RO.Exchange.Trace}
    (sdk : AdoptedV1SdkRows24 p sys cb rb cl)
    (joint : JointExternalAgreement24)
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (height : stackHeightLivenessRow) (clear : clearReturnDataLivenessRow)
    (sysvar : sysvarLivenessRow clk rent)
    (sched : Schedule 1 1)
    (bld : Public 1 1 → Live.Plan Unit Unit Npriv Qpriv 1)
    (W : NativeThreeStepWitness p sys vaultKey recipientKey feeKey masterKey cb rb cl
      clk rent s0 s1 s2 s3 q payOffer envOffer proofOffer trFull trVis)
    (hP2 : ∀ (E : Experiment Unit Unit Unit 1 1 Qpriv 1)
      (events : Sample Unit 1 Qpriv → List LedgerEvent24)
      (offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1)),
      Poseidon2OptionB3Bound E.law modelPoseidon24Ops events
        (fun s => derivedExtW E s (offers s)) (2 ^ 96 - 4096) 4096) :
    ∃ (E : Experiment Unit Unit Unit 1 1 Qpriv 1)
      (events : Sample Unit 1 Qpriv → List LedgerEvent24)
      (offers : Sample Unit 1 Qpriv → Nat → Option (Fin 1))
      (aSample : Sample Unit 1 Qpriv),
      E.pool.pid = p ∧ E.pool.vault = ⟨vaultKey, true⟩ ∧ aSample ∈ E.law.support ∧
      (E.run aSample).events = [.deposit 1000000000, .checkpoint, .spend q] ∧
      processor.process_instruction p W.aDep W.ixDep = .ok (.Ok ()) ∧
      processor.process_instruction p W.aCk W.ixCk = .ok (.Ok ()) ∧
      processor.process_instruction p W.aWd W.ixWd = .ok (.Ok ()) ∧
      cash ⟨vaultKey, true⟩ s0 = 890880 ∧
      cash ⟨vaultKey, true⟩ s1 = 1000890880 ∧
      cash ⟨vaultKey, true⟩ s3 = 713890880 ∧
      (s3 recipientKey).copied_lamports.val = (s2 recipientKey).copied_lamports.val + 250000000 ∧
      0 < paid q.withdrawal ∧
      Spent p s3 (ident q) ∧
      (∀ (aReplay : Slice AI) (ixReplay : Bytes) (n : Usize) (reqBytes : Bytes)
          (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
          (nf : Array U32 10#usize) (m : AI),
        AccountsMatchState24 cb cl s3 aReplay →
        classifyPoolMagic ixReplay = .asq2 →
        aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          ixReplay { «end» := n } = .ok reqBytes →
        aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
          .ok (.Ok req) →
        aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf →
        aspis_statement.poseidon24.encode_digest24_canonical nf = .ok q.serial →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = q.master →
        processor.process_instruction p aReplay ixReplay ≠ .ok (.Ok ())) ∧
      (∀ (s4 : State) (qReplay : Query),
        ident qReplay = ident q →
        ¬ processAtW24 p ⟨vaultKey, true⟩ cb cl s3 s4 (.spend qReplay)) ∧
      TheoremA5Result E (.native vaultKey) events offers (2 ^ 96 - 4096) 4096 ∧
      mass E.law (chronoFailure E (.native vaultKey) events offers) < 1 / (2 : ℝ) ^ 37
```

### 2.7 Constructed `v2_theoremB6_pin5` Witness on Step 3 (`funds11/NonVacuity.lean`)

**Before (`nonvacuity_theoremB6_V2_step3_pin5`):** assumed `E`, `ctx`, `C`, `A`, `crypto`, `hPres`, and the contradictory universally quantified `(hExec : ∀ b t, t k.vault = settled k.vault → E.run b = if committed b then ⟨s, t, [.spend (withdrawal k)]⟩ else ⟨s, s, []⟩)`.

**After (`nonvacuity_theoremB6_V2_step3_pin5`):**

```lean
theorem nonvacuity_theoremB6_V2_step3_pin5
    {R I V : Type} {cb : PoolCellBytes24} {cl : PoolCellLamports24} {rb clk rent}
    (E0 : Experiment R I V 1 1 Qpriv 2)
    (s : PoolPubkeyBytesRow) (h : Handles cb cl)
    {incinerator : PK} (hInc : keyAt s 14 ≠ incinerator)
    {H : V2.Sound.RO.Exchange.Bytes → V2.Refine.Block}
    (specSha : V2.Refine.SHA (extendLog H))
    (valloc : V2.Refine.Rev.VerifierAllocations)
    (sdk : AdoptedV1SdkRows24 (pk s program) (keyAt s 6) cb rb cl)
    (ext : JointExternalAgreement24)
    (clock : sysvarLivenessRow clk rent)
    (x : Checks (pk s program) (inputs s h) clk rent (keys s))
    (lay : x.layout = layout s) (len : x.len = some 48#usize)
    (run : adapter s h) (o : Operations s h)
    (agree : Agreement (keys s))
    (pre : Step12Prefix (cb := cb) (cl := cl) s incinerator)
    (C0 : E0.Coupling)
    (r0 : R) (hr0 : r0 ∈ E0.coins.support) (w0 : V2.Sound.RO.Exchange.Words Qpriv)
    (hCommit0 : (E0.out (r0, fun _ => key, w0)).1 = frozenTrace)
    (p2Pair : Poseidon2W24Pair E0.schedule pre.depSalt)
    (hP2B3 : ∀ (F : Experiment R I V 1 1 Qpriv 2)
      (events : Sample R 1 Qpriv → List LedgerEvent24)
      (offers : Sample R 1 Qpriv → Nat → Option (Fin 2)),
      Poseidon2OptionB3Bound F.law modelPoseidon24Ops events
        (fun b => derivedExtW F b (offers b)) (2 ^ 96 - 8192) 8192) :
    ∃ (t : State)
      (F : Experiment R I V 1 1 Qpriv 2)
      (events : Sample R 1 Qpriv → List LedgerEvent24)
      (offers : Sample R 1 Qpriv → Nat → Option (Fin 2))
      (hPid : F.pool.pid = pk s program),
      let spec : VaultCustodySpec F.pool.pid := hPid ▸ step3CustodySpec s incinerator
      let aSample : Sample R 1 Qpriv := (r0, fun _ => key, w0)
      TheoremB6Result F spec events offers (2 ^ 96 - 8192) 8192 384 ∧
      aSample ∈ F.law.support ∧
      (F.run aSample).events =
        [.deposit 1000000, .checkpoint, .spend pre.qTransfer, .checkpoint, .spend (withdrawal (keys s))] ∧
      processor.process_instruction (pk s program) (inputs s h) instruction = .ok (.Ok ()) ∧
      processAtPhysicalW24 (pk s program) (keyAt s 6) (step3CustodySpec s incinerator) cb cl (initial s) t
        (.spend (withdrawal (keys s))) ∧
      F.authorised aSample (withdrawal (keys s)) 1 ∧
      cash F.pool.vault pre.s0 = 0 ∧
      cash F.pool.vault (initial s) = 970000 ∧
      cash F.pool.vault (physical s (middle s)) = 720000 ∧
      cash F.pool.vault t = 683000 ∧
      mass F.law F.starkFailure < 1 / (2 : ℝ) ^ 37 ∧
      mass F.law (chronoFailure F spec events offers) < 1 / (2 : ℝ) ^ 37 ∧
      mass F.law F.redirect < 1 / (2 : ℝ) ^ 36 ∧
      Spent (pk s program) t (ident (withdrawal (keys s))) ∧
      (∀ (aReplay : Slice AI) (ixReplay : Bytes) (n : Usize) (reqBytes : Bytes)
          (req : aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24)
          (nf : Array U32 10#usize) (m : AI),
        AccountsMatchState24 cb cl t aReplay →
        classifyPoolMagic ixReplay = .asq2 →
        aspis_statement.pool_v1.f5w24_types.TERMINAL_REQUEST_24_BYTES = .ok n →
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
          ixReplay { «end» := n } = .ok reqBytes →
        aspis_statement.pool_v1.f5w24_types.PairForestTerminalRequest24.decode reqBytes =
          .ok (.Ok req) →
        aspis_statement.pool_v1.f5w24_types.PaymentPublic24.nullifier req.payment = .ok nf →
        aspis_statement.poseidon24.encode_digest24_canonical nf = .ok (withdrawal (keys s)).serial →
        Slice.index_usize aReplay 0#usize = .ok m →
        m.key = (withdrawal (keys s)).master →
        processor.process_instruction (pk s program) aReplay ixReplay ≠ .ok (.Ok ()))
```

## 3. Clean Compilation Receipts, Isolation Audit, and `#print axioms`

Before building any Lean module we ran `bash docs/v2-128/pin_check5.sh .` (**measured**: 38 passed, 0 failed) and a nested-comment-stripped lexical scan across all five `docs/v2-128/funds11/*.lean` files (**measured**: 0 occurrences of `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, `unsafe`, `implemented_by`, `extern`, or `partial` outside `#print axioms`). All five `funds11` modules were compiled sequentially in a fresh object directory on `BUILD_HOST` as `BUILD_USER` under `systemd-run --user --scope -q -p MemoryHigh=6G -p MemoryMax=8G -p MemorySwapMax=0` with `lean -j1 -M7000 -DElab.async=false` against verified read-only `V2-PIN-5` caches; all scratch directories were deleted afterwards. Recorded receipts ([funds11/runs.tsv](funds11/runs.tsv), **measured**):

| Module | Exit | Wall (s) | Peak RSS (KiB) | Swaps | Source SHA-256 | `#print axioms` reports |
| --- | ---: | ---: | ---: | ---: | --- | ---: |
| `funds11/RuntimeLinks` | `0` | `9.08` | `2,796,848` | `0` | `f41421e9384d506833e8466952f6252a4bcbb8fad32d6a77776bc5d4d5d1245b` | `18` |
| `funds11/OrderedHistory` | `0` | `22.09` | `5,067,788` | `0` | `98e6e39c9a0c3a91f066a970456e7838828753bf83a406a4a66fc40c8b9e4e2d` | `20` |
| `funds11/ComposedSoundness` | `0` | `3.13` | `4,855,780` | `0` | `16d198672f883efde1f47d49e1ec609ceb14df39c77e34ddc427ad91234b3aeb` | `7` |
| `funds11/NonVacuity` | `0` | `67.92` | `5,030,228` | `0` | `7a987aa49495ef734e6c36464bd45a72d0bb22784c8c655b03ddb4e6abff04d8` | `10` |
| `funds11/Isolation` | `0` | `5.47` | `4,858,676` | `0` | `ae64bb3f0df5215ff036ad07905bec3a85809f7fd88ef0de018918e56912de69` | `16` |

The verbatim 71-report `#print axioms` transcript is stored in [funds11/axioms.txt](funds11/axioms.txt) (**measured**, zero warnings, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero `native_decide`):

- Pure arithmetic, decoding-agreement, and byte-check theorems (`epsPairLeaf24_*`, `epsP2Coll24Real_*`, `seqPoseidon2Break24_mass_le`, `chrono_bound_q96_k1_lt`, `decode_digest24_canonical_pool_eq_verifier`, `pool_verifier_payment_decode_agree`, `pool_verifier_request_payment_agree`, `step3_vault_custody_bytes_match`): `[propext, Classical.choice, Quot.sound]` only (3 axioms, 0 externals).
- Direct Pool dispatch and duplicate-nullifier rejection (`duplicate_nullifier_rejected_by_process_instruction`, `process_instruction_as2d`, `process_instruction_as2c`, `process_instruction_asq2`): 3 standard axioms plus 62 Aeneas externals (65 total).
- Physical custody and authenticated ordered conservation (`processAtPhysicalW24_preserves_invariant`, `physical_custody_w24`, `orderedLedgerBridge_of_authenticated`, `ordered_utxo_and_vault_conservation_of_authenticated`, `inhabited_spl_processAtPhysicalW24_step3`): 3 standard axioms plus 80 Aeneas externals (83 total).
- Headline soundness and non-vacuity theorems (`v2_theoremA5_pin5`, `v2_theoremB6_pin5`, `v2_theoremB6_pin5_of_opening`, `nonvacuity_theoremA5_V2_nondegenerate_native`, `nonvacuity_theoremB6_V2_step3_pin5`): 3 standard axioms plus 81 Aeneas externals (84 total). Relative to `physical_custody_w24`, these five theorems replace the two root stdlib names `BoxArray.Insts.CoreConvertTryFromBoxSliceBoxSlice.try_from` and `alloc.vec.Vec.into_boxed_slice` with their `AspisV2Pool.`-scoped counterparts and add `core.str.converts.from_utf8`.

The `run_cmd` environment and transitive BFS audit in `funds11/Isolation.lean` exited `0` (5.47 s, 4,858,676 KiB peak RSS, 0 swaps, **measured**), confirming that zero witness-only liveness rows, zero declarations from `NonVacuity`/`Step3`/`Codec`/`Realisability`, and zero references to `ProposedAsq2VerifierCpiRow24` enter `ComposedSoundness`, while all six owner-adopted SPL/frame rows (`SPL-R1` through `SPL-R5` and `UnseededWritableFrameRow24`) are transitively used by `v2_theoremB6_pin5`.

## Where this comes from

Produced on branch `v2-128-funds11fix` against `V2-PIN-5` (`docs/v2-128/V2-PIN-5.md`), updating `docs/v2-128/funds11/{RuntimeLinks,OrderedHistory,ComposedSoundness,NonVacuity,Isolation}.lean`, `docs/v2-128/funds11/{check.sh,runs.tsv,axioms.txt}`, and `docs/v2-128/FUNDS11.md`.
