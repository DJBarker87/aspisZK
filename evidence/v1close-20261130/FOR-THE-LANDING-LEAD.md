# Landing record

Tip: HEAD (the commit containing this file). Frozen Lean sources and clean replay revision: `4c586815264`. Manifest: `evidence/v1close-20261130/MANIFEST-ADD-V1-66.tsv`; replay and audit receipts: `LEDGER-REPLAY.tsv`, `AUDIT-LEDGER.tsv`. Import fixes and selection conflicts are empty. Clean object path precedes published selection objects, followed by pinned external libraries; no lane objects were used.

The following are the five statements and axioms exactly as printed by Lean in the clean audit:

```lean
V1Close.baseline_public (pivot : Fin 10 → Bool) {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  (g : PTOP.SpecAttempt.Public F E (PTOP.ComposeArithmetic22P.SemanticChallenges22 F) 10 64 22) (base : Subfield F)
  (words : PTOP.ComposeArithmetic18P.CanonicalWords18 base) (ext : PVSim.Causal.E5 ≃ E)
  (tower : PTOP.LinkModel.TowerBasis base) (pre : PTOP.EarlyRows.Columns F 10) (index : ℕ) (variant : R0P.Variant)
  (terminal : (Fin 3 → Fin 17 → F) → List F → PTOP.ComposeArithmetic22P.SemanticChallenges22 F → F)
  (data : ℕ → PVSim.Causal.AttemptData) (publicInput : AspisRR.Public) (history : AspisRR.History)
  (domain queryPoint : ℕ → F × F) (foldPoint : ℕ → E × E) (earlyGuard : List PVSim.Causal.Q4 → Bool)
  (traceGuard guard4 : PVSim.Causal.PublicChallenges7 → Bool) (terminalShape : PTOP.TraceReadsP.TerminalShape pivot g)
  (Code : Finset (Fin 10 → Bool)) (hfacts : PTOP.ComposeFinal53.FamilyInactiveFacts pivot g.inactive Code)
  (hcode : Code.card = 810) (store : PVSim.Prelude.Store)
  (H :
    V1Close.InstalledAddress pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext index
        variant terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
        (V1Close.pubView
          (PTOP.ComposeFinal52P.I52 pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext pre
            index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
            (fun x x_1 => true) fun x => true)
          store) →
      AspisV8R19.SourceDuplexStep.State)
  (pc : PTOP.AspisPrivacyCertificate50P.PC50) {Pi : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
  (observe :
    (V1Close.InstalledAddress pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext index
          variant terminal domain queryPoint foldPoint earlyGuard traceGuard guard4
          (V1Close.pubView
            (PTOP.ComposeFinal52P.I52 pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext
              pre index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
              guard4 (fun x x_1 => true) fun x => true)
            store) →
        AspisV8R19.SourceDuplexStep.State) →
      PTOP.ComposeTerminal31P.Observation31
          (Pi × List (AspisV8R19.DuplexFrames.Bytes × AspisV8R19.SourceDuplexStep.State)) →
        Prop)
  (guard : PVSim.Causal.sourcePublicCheck publicInput = true)
  (facts :
    PTOP.ComposeCheckZero.witnessValidClear_added pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words
      tower pre index variant terminal) :
  PTOP.AspisPrivacyCertificate62.baselineInput62 pivot g base words ext tower pre index variant terminal
      (fun x x_1 => true) (fun x => true) data publicInput history domain queryPoint foldPoint earlyGuard traceGuard
      guard4 terminalShape Code hfacts hcode store
      (PTOP.ComposeFinal52P.I52 pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext pre
        index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
        (fun x x_1 => true) fun x => true)
      (H ∘
          V1Close.originalAddressIn pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext
            index variant terminal domain queryPoint foldPoint earlyGuard traceGuard guard4 pre data publicInput history
            store,
        pc)
      publish0 (observe H) =
    V1Close.simLawOnPublicOracle pivot g base words (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) tower ext
      terminal queryPoint foldPoint earlyGuard traceGuard guard4 index variant domain
      (V1Close.pubView
        (PTOP.ComposeFinal52P.I52 pivot g base (PTOP.ComposeArithmetic25P.layout25 pivot g ⋯ ⋯ ⋯) words tower ext pre
          index variant terminal data publicInput history domain queryPoint foldPoint earlyGuard traceGuard guard4
          (fun x x_1 => true) fun x => true)
        store)
      H pc publish0 observe
'V1Close.baseline_public' depends on axioms: [propext, Classical.choice, Quot.sound]
V1Close.privacy_one_spend_simulated {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E] {pivot : Fin 10 → Bool}
  (P : V1Close.PublicProtocol pivot F E) (v : V1Close.PublicView)
  (a : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.AspisData pivot F E)
  (hyp : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.OriginalHypotheses a) (hp : V1Close.protocolOf a = P)
  (hv : V1Close.pubView a.s a.store = v) {Pi R : Type} [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi)
  {Q1 Q2 : ℕ}
  (d :
    PTOP.PrivacyGame.Chain.TwoPhase (V1Close.PublicOracleAddress P v) AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.AdaptiveAspis.RawObservation Pi) R Q1 Q2)
  (mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ)
  (nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → AspisV8R19.SourceDuplexStep.State → ℚ)
  (walletKeys :
    PTOP.AspisPrivacyCertificate55fP.KeysProduct55 (Equiv.refl PTOP.AspisPrivacyCertificate50P.PC50)
      PTOP.AspisPrivacyCertificate62.nonceKey63 mu 190 nu)
  (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
  |V1Close.originalRealAcceptance P v a hyp hv publish0 d mu - V1Close.simAcceptanceProbability P v publish0 d mu| ≤
    ↑Q1 / 2 ^ 186 + (↑Q2 + 1256) / 2 ^ 159 + 1 / 2 ^ 108 + 1 / 2 ^ 200 + 8 * epsPole + 56 / 2 ^ 190
'V1Close.privacy_one_spend_simulated' depends on axioms: [propext, Classical.choice, Quot.sound]
V1Close.privacy_one_spend_two_witness {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E] {pivot : Fin 10 → Bool}
  (P : V1Close.PublicProtocol pivot F E) (a0 a1 : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.AspisData pivot F E)
  (h0 : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.OriginalHypotheses a0)
  (h1 : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.OriginalHypotheses a1) (hp0 : V1Close.protocolOf a0 = P)
  (hp1 : V1Close.protocolOf a1 = P) (hv : V1Close.pubView a0.s a0.store = V1Close.pubView a1.s a1.store) {Pi R : Type}
  [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) {Q1 Q2 : ℕ}
  (d :
    PTOP.PrivacyGame.Chain.TwoPhase (V1Close.PublicOracleAddress P (V1Close.pubView a0.s a0.store))
      AspisV8R19.SourceDuplexStep.State (PTOP.AspisPrivacyCertificate62.AdaptiveAspis.RawObservation Pi) R Q1 Q2)
  (mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ)
  (nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → AspisV8R19.SourceDuplexStep.State → ℚ)
  (walletKeys :
    PTOP.AspisPrivacyCertificate55fP.KeysProduct55 (Equiv.refl PTOP.AspisPrivacyCertificate50P.PC50)
      PTOP.AspisPrivacyCertificate62.nonceKey63 mu 190 nu)
  (epsPole : ℚ) (hEps : 0 ≤ epsPole) :
  |V1Close.originalRealAcceptance P (V1Close.pubView a0.s a0.store) a0 h0 ⋯ publish0 d mu -
        V1Close.originalRealAcceptance P (V1Close.pubView a0.s a0.store) a1 h1 ⋯ publish0 d mu| ≤
    2 * (↑Q1 / 2 ^ 186 + (↑Q2 + 1256) / 2 ^ 159 + 1 / 2 ^ 108 + 1 / 2 ^ 200 + 8 * epsPole + 56 / 2 ^ 190)
'V1Close.privacy_one_spend_two_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
V1Close.privacy_one_spend_two_witness_100 {F E : Type} [Field F] [Field E] [Fintype F] [Fintype E]
  {pivot : Fin 10 → Bool} (P : V1Close.PublicProtocol pivot F E)
  (a0 a1 : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.AspisData pivot F E)
  (h0 : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.OriginalHypotheses a0)
  (h1 : PTOP.AspisPrivacyCertificate62.AdaptiveAspis.OriginalHypotheses a1) (hp0 : V1Close.protocolOf a0 = P)
  (hp1 : V1Close.protocolOf a1 = P) (hv : V1Close.pubView a0.s a0.store = V1Close.pubView a1.s a1.store) {Pi R : Type}
  [Fintype Pi] (publish0 : PVSim.Causal.Publication → Pi) {Q1 Q2 : ℕ}
  (d :
    PTOP.PrivacyGame.Chain.TwoPhase (V1Close.PublicOracleAddress P (V1Close.pubView a0.s a0.store))
      AspisV8R19.SourceDuplexStep.State (PTOP.AspisPrivacyCertificate62.AdaptiveAspis.RawObservation Pi) R Q1 Q2)
  (mu : PTOP.AspisPrivacyCertificate50P.PC50 → ℚ)
  (nu : PTOP.AspisPrivacyCertificate50P.CoinCoord50 → AspisV8R19.SourceDuplexStep.State → ℚ)
  (walletKeys :
    PTOP.AspisPrivacyCertificate55fP.KeysProduct55 (Equiv.refl PTOP.AspisPrivacyCertificate50P.PC50)
      PTOP.AspisPrivacyCertificate62.nonceKey63 mu 190 nu)
  (epsPole : ℚ) (hEps : 0 ≤ epsPole) (hPole : 8 * epsPole ≤ 1 / 2 ^ 109 + 1 / 2 ^ 137) :
  |V1Close.originalRealAcceptance P (V1Close.pubView a0.s a0.store) a0 h0 ⋯ publish0 d mu -
        V1Close.originalRealAcceptance P (V1Close.pubView a0.s a0.store) a1 h1 ⋯ publish0 d mu| ≤
    2 * ((↑Q1 + ↑Q2 + 1) / 2 ^ 100)
'V1Close.privacy_one_spend_two_witness_100' depends on axioms: [propext, Classical.choice, Quot.sound]
V1Close.PinnedPayment.real_payment_full_simulated (platform : I1.PlatformWord64) (std : I2.StdRangeInclusiveContains)
  (trailing : I3.StdU16TrailingZerosAdopted16Nov) {R : Type} {Q1 Q2 : ℕ}
  (d :
    PTOP.PrivacyGame.Chain.TwoPhase
      (V1Close.PublicOracleAddress V1Close.PinnedPayment.protocol V1Close.PinnedPayment.view)
      AspisV8R19.SourceDuplexStep.State
      (PTOP.AspisPrivacyCertificate62.AdaptiveAspis.RawObservation
        (V1Close.PublicFullPublication V1Close.PinnedPayment.protocol V1Close.PinnedPayment.view))
      R Q1 Q2) :
  |V1Close.originalRealAcceptance V1Close.PinnedPayment.protocol V1Close.PinnedPayment.view V1Close.PinnedPayment.record
          ⋯ ⋯ V1Close.PinnedPayment.fullPublish d PTOP.Satisfier.walletMu -
        V1Close.simAcceptanceProbability V1Close.PinnedPayment.protocol V1Close.PinnedPayment.view
          V1Close.PinnedPayment.fullPublish d PTOP.Satisfier.walletMu| ≤
    ↑Q1 / 2 ^ 186 + (↑Q2 + 1256) / 2 ^ 159 + 1 / 2 ^ 108 + 1 / 2 ^ 200 + 8 * 0 + 56 / 2 ^ 190
'V1Close.PinnedPayment.real_payment_full_simulated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.collections.TryReserveError,
 alloc.vec.Vec.dedup,
 alloc.vec.Vec.reserve,
 alloc.vec.Vec.try_reserve_exact,
 core.num.U16.count_ones,
 core.num.U16.trailing_zeros,
 core.num.U32.reverse_bits,
 core.slice.Slice.sort_unstable,
 core.ops.range.RangeInclusive.contains,
 core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,
 core.option.Option.Insts.CoreOpsTry_traitTry.branch]
```

Assumptions, one line each (full expansions and payment status are in HYPOTHESES.md):

- `baseline_public`: field/finiteness, fixed protocol parameters and family facts, public guard, and `witnessValidClear_added`; the fixed payment supplies these model facts.
- `privacy_one_spend_simulated`: original hypothesis bundle, protocol and view bindings, wallet key product law, nonnegative epsilon; the fixed payment supplies its model bundles and wallet law, subject to the inherited platform/library premises.
- `privacy_one_spend_two_witness`: the preceding original hypotheses and bindings independently for each record, equal public views, shared protocol, observer, publication and wallet law; no second valid payment is constructed.
- `privacy_one_spend_two_witness_100`: those two-witness assumptions plus the printed epsilon inequality; no second valid payment is constructed.
- `PinnedPayment.real_payment_full_simulated`: the three explicit platform/library propositions printed above; the fixed model payment supplies the other original premises, not a runtime correspondence proof.

The secret-capturing guard control fails the requirement that both records bind to the same fixed protocol guards. The changing publication control fails the requirement that both use the same fixed full publisher and postprocessing. `V1HeadlineControls` compiles both controls; public-view equality alone does not constrain arbitrary callbacks.

The existing compiler-path bindings for BinMerkle32Path, BinMerkleNodeCodec, EmptyRoots and Occupancy remain LEAD TO CONFIRM; the official closure checker identifies archival duplicates, while the selected manifest has no selected-path conflict.
