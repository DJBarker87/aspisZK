# RR-KS round 88: clean extraction and separate events

Proved: arbitrary recovered words on a checked no-hit transcript yield extraction failure mass at most 2^-126; at nodeC the round 87 clean branch implies this bound, and pointwise failure mass is bounded by separate indicators for the two collision events and the transcript hit plus 2^-126. Open: bound the enriched transcript hit by the charged prefix, transport and average the single-pass failure-or-collision result, the ASK/honest-read split, campaign_D4 and its figure. These model theorems advance the D4 campaign theorem obligation; they do not establish it.

The model corresponds to item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statements

`lean/refine/AspisRRKS88Extract.lean:19`:

```lean
theorem extract_clean (D : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (pub : LiteralTranscript.Public) (pf : LiteralByteProtocol.Proof) (words : Words)
    (checks : LiteralAcceptanceTerminal.Checks pub
      ((LiteralByteProtocol.protocol D).transcript H pub (RawCutTranscriptRun.proof words pf) 33).rounds)
    (hno : ¬ GenericNoHit.hitFrom LiteralClassifier.bad pub []
      ((LiteralByteProtocol.protocol D).transcript H pub (RawCutTranscriptRun.proof words pf) 33).rounds) :
    AspisRR.RoundKS83.failureObservable pub words true ≤ 1/(2:ℚ)^126
```

`lean/refine/AspisRRKS88CleanBound.lean:15`:

```lean
theorem nodeC_clean_failure (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (ha : (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2 = true)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (hn : ¬ GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (input (canon P) H).statement []
      (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof 40).rounds) :
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P))))) true ≤ 1/(2:ℚ)^126
```

`lean/refine/AspisRRKS88Events.lean:24`:

```lean
theorem nodeC_failure_or_events (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q) :
    let run := eval H (HitMass.original D (decision separatedNode) (canon P))
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D (view run)
    let hit := GenericNoHit.hitFrom (AspisAcceptance.bad AspisOneTx.decodePairS)
      (input (canon P) H).statement []
      (transcriptR33 (pr D) (input (canon P) H).stored H (input (canon P) H).statement
        (enrich w (input (canon P) H)).proof 40).rounds
    AspisRR.RoundKS83.failureObservable (input (canon P) H).statement w run.2.2 ≤
      indicator (hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable run.1) +
      indicator (BinCombinedMerkleCollision.Coll iv Q run) + indicator hit + 1/(2:ℚ)^126
```

`extract_clean` is a model extraction result for arbitrary decoder, oracle, public input, proof and recovered words. Its hypotheses are terminal checks and absence of the classifier hit on that enriched transcript. It derives the word correspondence from the opening read; the bank allowance is proved, not assumed.

`nodeC_clean_failure` uses arbitrary decoder, prover, oracle, initial state and count. Its hypotheses are acceptance, the first-read budget, absence of each collision event, and absence of the enriched transcript hit. They describe the clean branch and do not restrict adversary submissions or queries. `nodeC_failure_or_events` retains only the first-read budget and bounds the pointwise extractor failure by separate event indicators; it does not bound or transport the transcript-hit mass. These are model theorems, not source refinements or campaign bounds.

The three focused compiles exit 0; receipts record source hashes, ordered search paths, resources and axiom audits. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 2 after the pointwise failure bound with separate events. Next show the enriched transcript hit is covered by the charged prefix, average and transport the bound with separate collision masses, then establish the ASK/honest-read split and campaign theorem. Status: target not yet established.
