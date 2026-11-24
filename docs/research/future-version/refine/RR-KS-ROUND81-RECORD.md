# RR-KS round 81: joint word and acceptance law

Proved: compiler replay preserves the joint law of node-parameterized recovered words and the acceptance decision. Open: extraction-failure transport, the separate failure and collision masses, campaign_D4 with the Q/Z read split, and its figure. This advances the D4 campaign theorem obligation; it does not establish it.

This is a model theorem. It applies to the nodeC model corresponding to item-29 emission 6e52deafce8; call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS81Joint.lean:15`

```lean
theorem words_accept_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (f : CanonicalCutEnrichedTranscript.Words → Bool → ℚ) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => f (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => f (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2)
```

The node address, decoder, decision, prover and observable are arbitrary; there are no hypotheses on submissions or queries. This preserves their joint distribution, including correlations. It does not establish that extraction failure is a function of these two values, nor does it transport collision events, which depend on the log.

The focused compile exits 0; its receipt records the source hash, resource measurements and axiom audit. Round 80's compiled dependency was reused. Landing check exits 0.

Next: connect the extractor's public input and failure event to the parameterized words, establish the single-pass failure-or-collision theorem with separate masses, and then campaign_D4 with adversary reads Z charged at capMax and total reads Q only in collision terms. Status: target not yet established.
