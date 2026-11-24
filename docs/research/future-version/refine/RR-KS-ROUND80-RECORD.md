# RR-KS round 80: parameterized word law

Proved: the node-parameterized recovered words have the same probability law before and after compiler replay, for every rational-valued word observable. Round 79 supplies nodeC word alignment and the accepted terminal arm. Open: joint extraction-failure transport, the single-pass failure-or-collision bound with separate masses, and campaign_D4 with the Q/Z read split and its numerical figure. This advances the D4 campaign theorem obligation; it does not establish it.

This is a model theorem, not a source-to-model refinement. The node layout corresponds to item-29 emission 6e52deafce8; call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS80Law.lean:16`

```lean
theorem words_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (f : CanonicalCutEnrichedTranscript.Words → ℚ) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => f (AspisRR.RoundKS79.wordsFromRun node D run)) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => f (AspisRR.RoundKS79.wordsFromRun node D run))
```

The node, decoder, decision, prover and observable are arbitrary parameters. There are no hypotheses constraining submitted proofs or queries. The equality concerns the marginal law of recovered words; it does not establish a joint law with acceptance or extraction failure. The focused compile exits 0 and its receipt records the source hash and axiom audit. Round 79's compiled dependencies were reused. Landing check exits 0.

Next: establish the joint event transport needed for the single-pass failure-or-collision bound, preserving separate failure and collision masses; then prove campaign_D4 with adversary reads Z charged at capMax and total reads Q only in collision terms. No campaign figure is established. Status: target not yet established.
