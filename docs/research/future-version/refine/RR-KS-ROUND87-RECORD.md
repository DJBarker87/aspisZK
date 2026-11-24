# RR-KS round 87: clean nodeC branch

Proved: on an accepted canonical nodeC run, outside both collision events and a transcript hit, the recovered-word enriched transcript satisfies the R1 terminal checks and no-hit condition. Open: charging the transcript hit to the prefix, the extraction-failure bound, the single-pass failure-or-collision bound, the ASK/honest-read split and campaign_D4. This model theorem advances the D4 campaign theorem obligation; it does not establish it.

The model corresponds to item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

## Statement

`lean/refine/AspisRRKS87Clean.lean:15`:

```lean
theorem clean_nodeC (D : LiteralByteProtocol.Decoder) (P : Prover)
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
    ∃ _checks : LiteralAcceptanceTerminal.Checks (input (canon P) H).statement
      ((LiteralByteProtocol.protocol D).transcript H (input (canon P) H).statement
        (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
          (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
          (input (canon P) H)).proof 33).rounds,
      ¬ GenericNoHit.hitFrom LiteralClassifier.bad (input (canon P) H).statement []
        ((LiteralByteProtocol.protocol D).transcript H (input (canon P) H).statement
          (enrich (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
            (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
            (input (canon P) H)).proof 33).rounds
```

The decoder, prover, oracle, initial state and budget are arbitrary. The hypotheses are acceptance, the permitted first-read budget, the absence of each of the two collision events, and the absence of the transcript-hit event. These are the clean event branch, not an assumption on adversary submissions or queries; the theorem makes no probability claim. It combines the accepted-row terminal alternative of round 86 with the existing clean extraction interface. It establishes a model result, not a source refinement or extractor failure bound.

The focused compile exits 0; the receipt records resources, the source hash, the ordered search path and axiom audit. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 2 at the clean event branch: prove the enriched transcript hit is covered by the charged prefix and use that event bound with extraction, then combine separate collision masses and transport the single-pass result. The ASK/honest-read split and campaign figure remain open. Status: target not yet established.
