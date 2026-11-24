# RR-KS round 84: separate event masses under replay

Proved: a node-parameterized extraction-failure-or-event mass is bounded by separate extraction-failure and event masses, with the extraction-failure mass transported to compiler replay and the event mass kept on the original run. Open: the nodeC extraction-failure bound, explicit collision bounds, the ASK/honest-read accounting, campaign_D4 and its figure. This model theorem advances the D4 campaign theorem obligation; it does not establish it. Item 1 and the terminal arm of item 2 are reused from rounds 78 and 79.

The model corresponds to item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. The emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS84Union.lean:24`:

```lean
theorem union_le_separate (node : Children → Bytes) (D : LiteralByteProtocol.Decoder)
    (d : Decision) (P : Prover) (event : RawCutProverCompiler.RunView → Prop) :
    lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable (unionMass node D event) ≤
      lazyMean (RawCutProverCompiler.experiment (AspisRec40.Decision.compiled D d
        (AspisRR.RoundKS79.wordsFromRun node D) P) (V D d)) emptyTable
        (fun run => AspisRR.RoundKS83.failureObservable run.2.1.1
          (AspisRR.RoundKS79.wordsFromRun node D run) run.2.2) +
      lazyMean (RawCutProverCompiler.experiment P (V D d)) emptyTable
        (fun run => indicator (event run))
```

`unionMass` averages over extractor coins the indicator of acceptance and extraction failure, or `event` on the original run. All parameters, including the event, are arbitrary. There are no hypotheses restricting submissions or queries. The theorem instantiates to nodeC and either collision event, but it does not bound either separate mass or prove preservation of a log-dependent event under replay. It is a model theorem, not a source refinement. Its focused compile exits 0; the receipt records the resource measurements and axiom audit. Earlier objects and the round 83 transport were reused. Landing check exits 0.

Stopped in item 2: the remaining clean extraction argument must turn the round 79 checks into a bound for the transported failure mass, then bound the nodeC collision events separately. After that, prove the requested read split and campaign theorem. Status: target not yet established.
