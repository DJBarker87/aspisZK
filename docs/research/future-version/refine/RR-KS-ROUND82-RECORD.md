# RR-KS round 82: joint public input and word law

Proved: compiler replay preserves the joint law of the public input, node-parameterized recovered words and acceptance. Open: identifying the nodeC extraction-failure event with a function of those observables, transporting the log-dependent collision events with separate masses, the single-pass failure-or-collision bound, and campaign_D4 and its figure. This model theorem advances the D4 campaign theorem obligation; it does not establish it. The accepted nodeC terminal arm was established in round 79 and is reused.

The model corresponds to item-29 emission 6e52deafce8, derived from c88da9f6fbd; call-graph check c00a8de6d66 is lexical, not a Lean proof. That emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS82Joint.lean:15`

```lean
theorem public_words_accept_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover)
    (f : Public → CanonicalCutEnrichedTranscript.Words → Bool → ℚ) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => f run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => f run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2)
```

The node, decoder, decision, prover and observable are arbitrary parameters, with no hypotheses constraining submitted proofs or queries. This law preserves correlations among all three observables; it does not establish that the existing extractor factors through these observables or that collision events are preserved. The focused compile exits 0; its receipt records the source hash, resource measurements and axiom audit. Round 81 and earlier dependencies were reused. Landing check exits 0.

Next: define and connect the nodeC extractor and failure mass to the joint observables, preserve the separate collision masses, and prove the single-pass bound. Then establish campaign_D4 with adversary reads Z charged at capMax and total reads Q only in collision terms, followed by the requested figure. Status: target not yet established.
