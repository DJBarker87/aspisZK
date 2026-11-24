# RR-KS round 83: extraction-failure observable

Proved: the node-parameterized extraction-failure score is an observable of public input, recovered words and acceptance, and its mass is preserved under compiler replay. Its extraction pipeline agrees definitionally with the existing recorded extractor when given that extractor's recovered words. Open: the single-pass failure-or-collision bound with separate masses, the campaign theorem with the ASK/honest-read split, and the campaign figure. This model result advances the D4 campaign theorem obligation; it does not establish it. Item 1 and the accepted terminal arm of item 2 are reused from rounds 78 and 79.

The model corresponds to item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statements

`lean/refine/AspisRRKS83Failure.lean:32`:

```lean
theorem failure_law (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) :
    lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
      (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
      (fun run => failureObservable run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) =
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
      (fun run => failureObservable run.2.1.1 (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2)
```

Here `failureObservable` is the private-coin mean of acceptance and `extractWords = none`. `extractWords` parses the public and runs the existing fixed-word extraction pipeline on the supplied words. All parameters are arbitrary; there are no hypotheses on submissions or queries. The theorem applies to nodeC by instantiation. It transports this failure score, not log-dependent collision events.

`lean/refine/AspisRRKS83Extractor.lean:13`:

```lean
theorem extractWords_recorded (run : RawCutProverCompiler.RunView)
    (coins : GSConcreteByteDecoderBank.RawCoins) :
    extractWords run.2.1.1 (RawCutWordsFromRunExecutableBin.wordsFromRun run) coins =
      RawRecordedPublicSpendExtractorBin.extract run coins

theorem failureObservable_recorded (run : RawCutProverCompiler.RunView) :
    failureObservable run.2.1.1 (RawCutWordsFromRunExecutableBin.wordsFromRun run) run.2.2 =
      RawRecordedOracleExtractionMassBin.failureMass run
```

These equalities have no hypotheses. The existing recorded words use the earlier binary-node recovery; these equalities identify the common extraction pipeline, not an equality between that recovery and nodeC recovery. The two focused compiles exit 0; their receipts record resource measurements and axiom audits. Earlier objects were reused. Landing check exits 0.

Stopped during item 2 after failure-score transport. Next derive the nodeC clean extraction argument and bound failure and collision masses separately; then generalize the hit accounting to charge ASK reads by capMax and honest reads by route mass before proving campaign_D4 and its requested numerical comparison. Status: target not yet established.
