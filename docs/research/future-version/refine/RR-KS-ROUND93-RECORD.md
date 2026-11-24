# RR-KS round 93: failure to charged read

Proved: outside two separate collision events, a nodeC extraction failure above the clean threshold implies a bad row with a charged first read, using the nodeC words recovered from the charged base. Open: the fixed decoder's nodeC word alignment, the decoder/following-chain bad-event implication, averaged separate-mass transport, the ASK/honest-read split, and campaign_D4. This model theorem advances the D4 campaign theorem obligation; it does not establish it.

The model is considered against item-29 emission 6e52deafce8 derived from c88da9f6fbd. The call-graph check c00a8de6d66 is lexical, not a Lean proof. This emission is not a pin of record: fixtures and devnet deployment remain outstanding. Measured public byte lengths are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope. Deployed-verifier refinement remains paused.

`lean/refine/AspisRRKS93FailureRead.lean:22`:

```lean
theorem failure_has_charged_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (hc : ¬ hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1)
    (hb : ¬ BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))))
    (failure : 1/(2:ℚ)^126 < AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
      (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2) :
    let i := (eval H (canon P)).2
    let w := AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
      (eval H (ChargePrefix.base D P))
    let rs := (transcriptR33 (pr D) i.stored H i.statement
      (RawCutTranscriptRun.proof w i.proof) 40).rounds
    ∃ n, ∃ hn : n < rs.length,
      AspisAcceptance.bad AspisOneTx.decodePairS ⟨i.statement, rs.take n⟩ (rs[n]'hn).1 (rs[n]'hn).2 ∧
      n < 40 ∧ ∃ a,
      firstCell (chainR33 (pr D) i.stored H i.statement i.proof n) = some a ∧
      a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst ∧
      chainR33 (pr D) i.stored H i.statement (RawCutTranscriptRun.proof w i.proof) n =
        chainR33 (pr D) i.stored H i.statement i.proof n 
```

This is a pointwise model consequence of the round 88 separate-events bound, round 91 hit-chain theorem, and round 92 word stability. The budget hypothesis is a query-count budget. The collision exclusions and the failure threshold describe the event being analyzed, not constraints on submissions or queries. The decoder, prover, oracle and collision parameters are otherwise arbitrary. The conclusion identifies a bad row and a read, but does not show that the fixed decoder recovers nodeC words or classifies that read as bad. The source is not a source-to-model refinement.

The focused X20 compile exits 0; the receipt records the source hash, resource use, search path and axiom audit. Existing dependency objects were reused. Landing check exits 0.

Stopped within item 2 at the fixed decoder word alignment: its word chooser uses the legacy binary construction, while nodeC recovery is parameterized by the node address. The next deliverable is to connect the reconstructed prefix and message to nodeC recovered words, then prove the bad-event implication and average the separate masses. Item 3 and the campaign figure remain open. Status: target not yet established.
