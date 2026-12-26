import funds12.VariableRedirect

/-!
# Composed V2 End-to-End Soundness on `V2-PIN-6` (`FUNDS17`)

Headline V2 soundness theorems on `V2-PIN-6` (`AspisV2/Funs.lean` `6449e344`,
`AspisV2Pool/Funs.lean` `3083671b`) on unified `V2-PIN-6` externals (74-axiom footprint),
starting from a real width-24 `AS2I` pool initialisation (`As2iGenesis24`) and deriving
`AcceptedW24On` from `PhysicalHistoryW24` + adopted `Asq2VerifierCpiRow24`:

1. **Genesis-initialised, `AcceptedW24On`-derived headlines (`GenesisExecutedVisibleRuntime`,
   `GenesisExecutedTraceRuntime`, `GenesisExecutedPhysicalRuntime`)**:
   `v2_theoremA5_pin5`, `v2_theoremA5_pin5_call`, `v2_theoremB6_pin5`, and
   `v2_theoremB6_pin5_level` derive `vaultEq`, `valid` (for native SOL; static pre-genesis
   key validity for SPL), `inv0`, `NoPoolCheckpointsAt24`, and `EmptyPoolLanesAt24` from
   real `AS2I` execution on a freshly deployed Pool program (`PreGenesisDeployment24`), derive
   canonical `cpi` and `AcceptedW24On` from `PhysicalHistoryW24` + `Asq2VerifierCpiRow24`,
   drop `hAsks` from unaided `v2_theoremA5_pin5`, and retain only the narrowest RO-logging
   residual `VerifierRoLogged24` plus the game-definition boundaries (`submittedOfSpend`,
   `wireAccounted`, `chargeLe`).
2. **Post-genesis and compatibility corollaries**: the post-genesis `FUNDS16` headlines are
   retained as `v2_theoremA5_pin5_postGenesis`, `v2_theoremA5_pin5_call_postGenesis`,
   `v2_theoremB6_pin5_postGenesis`, and `v2_theoremB6_pin5_level_postGenesis`, and the legacy
   `PhysicalRuntimeOn` / `VisibleRuntimeOn` / `PhysicalRuntime` theorems remain as
   `v2_theoremA5_pin5_compat`, `v2_theoremA5_pin5_of_physical`, `v2_theoremB6_pin5_compat`,
   and `v2_theoremB6_pin5_level_compat`.
3. **Strict isolation**: imports ZERO witness-only liveness rows, ZERO non-vacuity / Step-3
   capture modules, and ZERO remaining PROPOSED rows (verified mechanically by
   `funds12/Isolation.lean`).

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

open scoped Classical V2.Sound.Concrete
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

namespace V2.Funds12

open Aeneas Aeneas.Std AspisV2Pool
open V2.Funds.BoundedCollision V2.Funds.MerkleForest24 V2.Funds.UtxoConservation24
open V2.Funds2.RuntimeRows24 V2.Funds2.VaultCustody24
open V2.Funds5 V2.Funds5P V2.Funds10
open V2.Compose V2.Funds11 V2.Campaign V2Model V2.SimSound3 V2.ZK3
open V2.ZK3.Campaign.Seeded.Online.Wire V2.Redirect2 V2.Cost2

section RestatedTheorems

variable {R I V : Type} {h m Q k : ℕ} {lmeter : V2.Funds11.LedgerMeter}

/-! ## 1. Result Bundles (`TheoremA5CallResult`, `TheoremB6Result12`, `TheoremB6LevelResult12`) -/

/-- **Call-level unaided soundness and physical custody result (`TheoremA5CallResult`)**:
identical to `TheoremA5Result`'s unaided STARK soundness, marker uniqueness, and physical
native-SOL / legacy-SPL vault custody, parameterized directly by the executed verifier `Call`
(independent of `E.offer`, `Fin k`, and `replayOn`). -/
structure TheoremA5CallResult (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid) (cpi : CpiMap R h Q) : Prop where
  /-- Every settled spend extracts a valid D1 spend witness for its canonical executed-call
  payment `(payOfPub c.pub, envOfPub c.pub)` except with probability `≤ starkTerm Q k + shaTerm Q`. -/
  sound : mass E.law (starkFailureCall E cpi) ≤ starkTerm Q k + shaTerm Q
  /-- Nullifier marker uniqueness, monotonic retention, freshness, and occupancy (D5/D9). -/
  markers : ∀ s,
    ((E.spends s).map ident).Nodup ∧
    Keeps E.pool.pid (E.run s).initial (E.run s).final ∧
    (∀ q ∈ E.spends s, ¬ Spent E.pool.pid (E.run s).initial (ident q) ∧
      Spent E.pool.pid (E.run s).final (ident q))
  /-- Physical vault custody on both native SOL and legacy SPL vaults with call-level
  D1 witness extraction (ZERO `replayOn`). -/
  physicalCustody : ∀ s,
    spec.invariant (E.run s).final ∧
    cash E.pool.vault (E.run s).initial + ((E.run s).events.map incoming).sum ≤
      cash E.pool.vault (E.run s).final + ((E.run s).events.map outgoing).sum ∧
    (∀ q ∈ E.spends s, ∃! c, authorisedCall E cpi s q c) ∧
    (cash E.pool.vault (E.run s).final < cash E.pool.vault (E.run s).initial →
      ∃ q c, 0 < paid q.withdrawal + paid q.fee ∧
        authorisedCall E cpi s q c ∧
        (¬ E.missed s → ∃ w, extractedCall E s c w)) ∧
    ∀ q ∈ E.spends s, ∀ profile release pool domain lane seq live pay,
      AspisV2.r1_pool_adapter_w24.binding_24 profile release pool domain lane seq live pay =
      AspisV2Pool.pair_forest_w24.binding_24 profile release pool domain lane seq live
        (Aeneas.Std.Array.to_slice pay)

/-- **Full Composed V2 End-to-End Security Result (`TheoremB6Result12` on `V2-PIN-6`)**:
combines `TheoremA5Result` (STARK soundness, quantitative chronological UTXO conservation,
marker uniqueness, physical native-SOL / legacy-SPL vault custody), adaptive variable-payment
redirect resistance over `redirectOn E cpi` via `wireAlgorithm E.build` and `E.Coupling`, and
130.24-bit multi-user privacy. -/
structure TheoremB6Result12 (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (cpi : CpiMap R h Q)
    (events : Sample R h Q → List LedgerEvent24)
    (offers : Sample R h Q → Nat → Option (Fin k))
    (external allowance U : ℕ) : Prop where
  /-- Unaided soundness, quantitative chronological UTXO conservation, marker uniqueness,
  and physical native-SOL / legacy-SPL vault custody. -/
  a5 : TheoremA5Result E spec events offers external allowance
  /-- Adaptive variable-payment redirect resistance (arbitrary amounts, fees, recipients,
  transfer/withdrawal kind, anchor roots, and proofs chosen adaptively by `E.build`). -/
  resistance : mass E.law (redirectOn E cpi) ≤
    overheadPriv + V2.Redirect2.openingBound (V2.Campaign.work Npriv Qpriv k U) h m
  /-- Multi-user privacy (`< 2^-130.24`) from `C : E.Coupling`. -/
  privacy : (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    V2.ZK3.Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10 ^ 45 < privacyLimitWithSeed ∧ privacyLimitWithSeed < 620902 / 10 ^ 45 ∧
    privacyLimitWithSeed < V2.ZK3.dy 130

/-- Work-curve `level` variant of `TheoremB6Result12` (using `OwnerNfPreLevel` and
`NullifierCRLevel` at `level t = min 1 (t / 2^128)`). -/
structure TheoremB6LevelResult12 (E : Experiment R I V h m Q k)
    (spec : VaultCustodySpec E.pool.pid)
    (cpi : CpiMap R h Q)
    (events : Sample R h Q → List LedgerEvent24)
    (offers : Sample R h Q → Nat → Option (Fin k))
    (external allowance U : ℕ) : Prop where
  a5 : TheoremA5Result E spec events offers external allowance
  resistance : mass E.law (redirectOn E cpi) ≤
    overheadPriv + 2 * level (V2.Campaign.work Npriv Qpriv k U)
  privacy : (∀ s, (E.out s).1.Sublist (E.trace s)) ∧
    V2.ZK3.Close E.observed E.simulated privacyLimitWithSeed ∧
    620900 / 10 ^ 45 < privacyLimitWithSeed ∧ privacyLimitWithSeed < 620902 / 10 ^ 45 ∧
    privacyLimitWithSeed < V2.ZK3.dy 130

/-! ## 2. Headline Genesis-Initialised, `AcceptedW24On`-Derived Theorems (`FUNDS17`) -/

/-- **Headline Unaided V2 Soundness, Physical Custody, and Chronological UTXO Conservation
(`v2_theoremA5_pin5`, `AS2I`-initialised and `AcceptedW24On`-derived)**:
starting from a real width-24 `AS2I` pool initialisation (`As2iGenesis24`) executed on a
freshly deployed Pool program (`PreGenesisDeployment24`), derives `vaultEq`, `valid` (`True`
for native SOL; static pre-genesis key validity for SPL), `inv0`, `NoPoolCheckpointsAt24`,
`EmptyPoolLanesAt24`, canonical `cpi`, and `AcceptedW24On` (from `PhysicalHistoryW24` +
adopted `Asq2VerifierCpiRow24`), and eliminates `hAsks` completely from unaided soundness.
Retains only the narrowest RO-instantiation residual `VerifierRoLogged24` on `G.toExperiment.trace s`
and the `k`-submission-slot game-definition boundary `submittedOfSpend`, on unified `V2-PIN-6`
externals (74-axiom footprint). -/
theorem v2_theoremA5_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : GenesisExecutedTraceRuntime G spec)
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance) :
    TheoremA5Result G.toExperiment spec events offers external allowance := by
  have hBase := genesis_derives_experiment_base G.toExperiment rt.sdk rt.genesis
  refine ⟨rt.sound verifier_checked,
    GenesisExecutedTraceRuntime.chronoFailure_mass_le G verifier_checked rt ctx, ?_, ?_⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk hBase.1 (hBase.2.2 s) (rt.history s)
    exact ⟨hPhys.unique, hPhys.retained, fun q hq => ⟨hPhys.fresh q hq, hPhys.occupied q hq⟩⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk hBase.1 (hBase.2.2 s) (rt.history s)
    have hVault : G.toExperiment.pool.vault = spec.toVault := hBase.2.1
    refine ⟨hPhys.invariant, by rw [hVault]; exact hPhys.balanceLe,
      rt.authorised_of_spend s, ?_, fun q _ => cross_crate_binding_24_eq⟩
    intro hDrop
    rw [hVault] at hDrop
    obtain ⟨q, hq, hpos, _⟩ :=
      physical_payout_requires_proof_w24 rt.sdk hBase.1 (hBase.2.2 s) (rt.history s) hDrop
    obtain ⟨i, auth⟩ := rt.authorised_of_spend s q hq
    exact ⟨q, i, hpos, auth, rt.extract_of_authorised verifier_checked auth⟩

/-- **Headline Call-Level Unaided V2 Soundness and Physical Custody (`v2_theoremA5_pin5_call`,
`AS2I`-initialised and `AcceptedW24On`-derived)**: holds on ANY `E : Experiment` from
`GenesisExecutedPhysicalRuntime E spec` alone (ZERO `vaultEq`, ZERO `inv0`, ZERO `valid` for
native SOL, ZERO `cpi` parameter, ZERO `AcceptedW24On`, ZERO `submittedOfSpend`, ZERO `hAsks`,
ZERO `replayOn`, ZERO `TwoSliceAgreement`, ZERO `E.Coupling`, ZERO experiment restatement). -/
theorem v2_theoremA5_pin5_call (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    (rt : GenesisExecutedPhysicalRuntime E spec) :
    TheoremA5CallResult E spec rt.cpi := by
  have rtExec := rt.toExecutedPhysicalRuntime
  refine ⟨rtExec.sound_call verifier_checked, ?_, ?_⟩
  · intro s
    have hPhys := physical_custody_w24 rtExec.sdk rtExec.valid (rtExec.inv0 s) (rtExec.history s)
    exact ⟨hPhys.unique, hPhys.retained, fun q hq => ⟨hPhys.fresh q hq, hPhys.occupied q hq⟩⟩
  · intro s
    have hPhys := physical_custody_w24 rtExec.sdk rtExec.valid (rtExec.inv0 s) (rtExec.history s)
    refine ⟨hPhys.invariant, by rw [rtExec.vaultEq]; exact hPhys.balanceLe,
      rtExec.authorisedCall_unique_of_spend s, ?_, fun q _ => cross_crate_binding_24_eq⟩
    intro hDrop
    rw [rtExec.vaultEq] at hDrop
    obtain ⟨q, hq, hpos, _⟩ :=
      physical_payout_requires_proof_w24 rtExec.sdk rtExec.valid (rtExec.inv0 s) (rtExec.history s) hDrop
    obtain ⟨c, auth, _⟩ := rtExec.authorisedCall_unique_of_spend s q hq
    exact ⟨q, c, hpos, auth, rtExec.extract_of_authorisedCall verifier_checked auth⟩

/-- **Headline Composed V2 End-to-End Soundness Theorem (`v2_theoremB6_pin5`, `AS2I`-initialised
and `AcceptedW24On`-derived)**: derives `vaultEq`, `valid` (native), `inv0`,
`NoPoolCheckpointsAt24`, `EmptyPoolLanesAt24`, canonical `cpi`, and `AcceptedW24On` from a real
width-24 `AS2I` pool initialisation (`As2iGenesis24`) and `PhysicalHistoryW24` + adopted
`Asq2VerifierCpiRow24`. Retains only pre-genesis deployment facts (`PreGenesisDeployment24`),
the narrowest visible-trace RO-instantiation residual `VerifierRoLogged24` on `(out s).1`,
the adversary game-definition bounds (`submittedOfSpend`, `wireAccounted`, `chargeLe`),
honest-user `Coupling`, and standard cryptographic assumptions (`Poseidon2OptionB3Bound`,
`OwnerNfPre`, `NullifierCR`) on unified `V2-PIN-6` externals (74-axiom footprint). -/
theorem v2_theoremB6_pin5 (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : GenesisExecutedVisibleRuntime G spec)
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPre meter)
    (cr : NullifierCR meter) :
    TheoremB6Result12 G.toExperiment spec rt.cpi events offers external allowance U :=
  ⟨v2_theoremA5_pin5 G (rt.toGenesisExecutedTraceRuntime C.asks) ctx,
   variable_redirectOn_le_executed G verifier_checked rt.toExecutedVisibleRuntime C paid pre cr,
   ⟨C.asks, G.toExperiment.privacy C⟩⟩

/-- **Headline 128-Bit Work-Curve `level` Form (`v2_theoremB6_pin5_level`, `AS2I`-initialised
and `AcceptedW24On`-derived)**: identical premises to `v2_theoremB6_pin5` with
`OwnerNfPreLevel` and `NullifierCRLevel`. -/
theorem v2_theoremB6_pin5_level (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : GenesisExecutedVisibleRuntime G spec)
    (ctx : GenesisOrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter)
    (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 G.toExperiment spec rt.cpi events offers external allowance U :=
  ⟨v2_theoremA5_pin5 G (rt.toGenesisExecutedTraceRuntime C.asks) ctx,
   variable_redirectOn_level_le_executed G verifier_checked rt.toExecutedVisibleRuntime C paid pre cr,
   ⟨C.asks, G.toExperiment.privacy C⟩⟩

/-! ## 2b. Post-Genesis Corollaries (`FUNDS16` `ExecutedVisibleRuntime` / `ExecutedPhysicalRuntime` Form) -/

/-- Post-genesis corollary of `v2_theoremA5_pin5` accepting explicit `ExecutedVisibleRuntime`
and `OrderedNoteContext` (retained for backward compatibility with post-genesis fixtures). -/
theorem v2_theoremA5_pin5_postGenesis (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid}
    {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (hAsks : ∀ s, (G.toExperiment.out s).1.Sublist (G.toExperiment.trace s))
    (ctx : OrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance) :
    TheoremA5Result G.toExperiment spec events offers external allowance := by
  refine ⟨rt.sound verifier_checked hAsks,
    ExecutedVisibleRuntime.chronoFailure_mass_le G verifier_checked rt ctx, ?_, ?_⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    exact ⟨hPhys.unique, hPhys.retained, fun q hq => ⟨hPhys.fresh q hq, hPhys.occupied q hq⟩⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    have hVault : G.toExperiment.pool.vault = spec.toVault := rt.vaultEq
    refine ⟨hPhys.invariant, by rw [hVault]; exact hPhys.balanceLe,
      rt.authorised_of_spend hAsks s, ?_, fun q _ => cross_crate_binding_24_eq⟩
    intro hDrop
    rw [hVault] at hDrop
    obtain ⟨q, hq, hpos, _⟩ :=
      physical_payout_requires_proof_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s) hDrop
    obtain ⟨i, auth⟩ := rt.authorised_of_spend hAsks s q hq
    exact ⟨q, i, hpos, auth, rt.extract_of_authorised verifier_checked auth⟩

/-- Post-genesis corollary of `v2_theoremA5_pin5_call` accepting explicit `ExecutedPhysicalRuntime`. -/
theorem v2_theoremA5_pin5_call_postGenesis (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    (rt : ExecutedPhysicalRuntime E spec cpi) :
    TheoremA5CallResult E spec cpi := by
  refine ⟨rt.sound_call verifier_checked, ?_, ?_⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    exact ⟨hPhys.unique, hPhys.retained, fun q hq => ⟨hPhys.fresh q hq, hPhys.occupied q hq⟩⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    refine ⟨hPhys.invariant, by rw [rt.vaultEq]; exact hPhys.balanceLe,
      rt.authorisedCall_unique_of_spend s, ?_, fun q _ => cross_crate_binding_24_eq⟩
    intro hDrop
    rw [rt.vaultEq] at hDrop
    obtain ⟨q, hq, hpos, _⟩ :=
      physical_payout_requires_proof_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s) hDrop
    obtain ⟨c, auth, _⟩ := rt.authorisedCall_unique_of_spend s q hq
    exact ⟨q, c, hpos, auth, rt.extract_of_authorisedCall verifier_checked auth⟩

/-- Post-genesis corollary of `v2_theoremB6_pin5` accepting explicit `ExecutedVisibleRuntime`. -/
theorem v2_theoremB6_pin5_postGenesis (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid}
    {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (ctx : OrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPre meter)
    (cr : NullifierCR meter) :
    TheoremB6Result12 G.toExperiment spec cpi events offers external allowance U :=
  ⟨v2_theoremA5_pin5_postGenesis G rt C.asks ctx,
   variable_redirectOn_le_executed G verifier_checked rt C paid pre cr,
   ⟨C.asks, G.toExperiment.privacy C⟩⟩

/-- Post-genesis corollary of `v2_theoremB6_pin5_level` accepting explicit `ExecutedVisibleRuntime`. -/
theorem v2_theoremB6_pin5_level_postGenesis (G : ExecutedExperiment R I V h m Q k)
    {spec : VaultCustodySpec G.pool.pid}
    {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : ExecutedVisibleRuntime G spec cpi)
    (ctx : OrderedNoteContext lmeter G.toExperiment spec masterKey events offers external allowance)
    (C : G.toExperiment.Coupling)
    (paid : wireAccounted G.schedule G.build meter U)
    (pre : OwnerNfPreLevel meter)
    (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 G.toExperiment spec cpi events offers external allowance U :=
  ⟨v2_theoremA5_pin5_postGenesis G rt C.asks ctx,
   variable_redirectOn_level_le_executed G verifier_checked rt C paid pre cr,
   ⟨C.asks, G.toExperiment.privacy C⟩⟩

/-! ## 3. Compatibility Corollaries (`PhysicalRuntimeOn` / `VisibleRuntimeOn` / `PhysicalRuntime`) -/

/-- Compatibility corollary for legacy `PhysicalRuntimeOn` (carries `replayOn`). -/
theorem v2_theoremA5_pin5_compat (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : PhysicalRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext lmeter E spec masterKey events offers external allowance) :
    TheoremA5Result E spec events offers external allowance := by
  refine ⟨rt.sound verifier_checked, PhysicalRuntimeOn.chronoFailure_mass_le E verifier_checked rt ctx, ?_, ?_⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    exact ⟨hPhys.unique, hPhys.retained, fun q hq => ⟨hPhys.fresh q hq, hPhys.occupied q hq⟩⟩
  · intro s
    have hPhys := physical_custody_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s)
    refine ⟨hPhys.invariant, by rw [rt.vaultEq]; exact hPhys.balanceLe,
      rt.authorised_of_spend s, ?_, fun q _ => cross_crate_binding_24_eq⟩
    intro hDrop
    rw [rt.vaultEq] at hDrop
    obtain ⟨q, hq, hpos, _⟩ :=
      physical_payout_requires_proof_w24 rt.sdk rt.valid (rt.inv0 s) (rt.history s) hDrop
    obtain ⟨i, auth⟩ := rt.authorised_of_spend s q hq
    exact ⟨q, i, hpos, auth, rt.extract_of_authorised verifier_checked auth⟩

/-- Compatibility corollary lifting legacy `V2.Funds11.PhysicalRuntime` via
`PhysicalRuntimeOn.ofPhysicalRuntime`. -/
theorem v2_theoremA5_pin5_of_physical (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance : ℕ}
    (rt : PhysicalRuntime E spec)
    (ctx : OrderedNoteContext lmeter E spec masterKey events offers external allowance) :
    TheoremA5Result E spec events offers external allowance := by
  obtain ⟨cpi, rtOn⟩ := PhysicalRuntimeOn.ofPhysicalRuntime rt
  exact v2_theoremA5_pin5_compat E rtOn ctx

/-- Compatibility corollary for legacy `VisibleRuntimeOn` (carries `replayVisible`). -/
theorem v2_theoremB6_pin5_compat (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : VisibleRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext lmeter E spec masterKey events offers external allowance)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPre meter)
    (cr : NullifierCR meter) :
    TheoremB6Result12 E spec cpi events offers external allowance U :=
  ⟨v2_theoremA5_pin5_compat E (rt.toPhysicalRuntimeOn C.asks) ctx,
   variable_redirectOn_le E verifier_checked rt C paid pre cr,
   ⟨C.asks, E.privacy C⟩⟩

/-- Compatibility corollary for legacy `VisibleRuntimeOn` (`level` work-curve form). -/
theorem v2_theoremB6_pin5_level_compat (E : Experiment R I V h m Q k)
    {spec : VaultCustodySpec E.pool.pid}
    {cpi : CpiMap R h Q}
    {masterKey : PK}
    {events : Sample R h Q → List LedgerEvent24}
    {offers : Sample R h Q → Nat → Option (Fin k)}
    {external allowance U : ℕ}
    {meter : Meter h m k (Live.Tape Npriv Qpriv)}
    (rt : VisibleRuntimeOn E spec cpi)
    (ctx : OrderedNoteContext lmeter E spec masterKey events offers external allowance)
    (C : E.Coupling)
    (paid : wireAccounted E.schedule E.build meter U)
    (pre : OwnerNfPreLevel meter)
    (cr : NullifierCRLevel meter) :
    TheoremB6LevelResult12 E spec cpi events offers external allowance U :=
  ⟨v2_theoremA5_pin5_compat E (rt.toPhysicalRuntimeOn C.asks) ctx,
   variable_redirectOn_level_le E verifier_checked rt C paid pre cr,
   ⟨C.asks, E.privacy C⟩⟩

end RestatedTheorems

#print axioms v2_theoremA5_pin5
#print axioms v2_theoremA5_pin5_call
#print axioms v2_theoremB6_pin5
#print axioms v2_theoremB6_pin5_level
#print axioms v2_theoremA5_pin5_postGenesis
#print axioms v2_theoremA5_pin5_call_postGenesis
#print axioms v2_theoremB6_pin5_postGenesis
#print axioms v2_theoremB6_pin5_level_postGenesis
#print axioms v2_theoremA5_pin5_compat
#print axioms v2_theoremA5_pin5_of_physical
#print axioms v2_theoremB6_pin5_compat
#print axioms v2_theoremB6_pin5_level_compat

end V2.Funds12
