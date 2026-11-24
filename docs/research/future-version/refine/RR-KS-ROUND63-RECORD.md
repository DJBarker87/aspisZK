# RR-KS round 63: chain propagation

Proved a model-level induction propagating membership in a cut along a supplied recorded nodeC chain, or producing the existing nodeC collision event. Actual accepted-run cut recovery remains open, as do word alignment, the single-pass failure-or-collision transport and campaign_D4. This advances the D4 campaign theorem obligation; it does not establish it.

`AspisRR.RoundKS63.chain_in_cut_or_collision` ([source](../lean/refine/AspisRRKS63Cut.lean)) has the following statement, with namespaces opened as in the source:

```lean
∀ (iv : State) (H : Bytes → State) (tr : List (Bytes × State)) (Q : Nat),
  (∀ q ∈ tr, q.2 = H q.1) → firstReads emptyTable tr ≤ Q →
  ∀ (frame : Bytes) (chain : List Bytes), linked H chain →
    (∀ a ∈ chain, Read tr a) →
    (∀ a ∈ chain.take 1, Read (cut tr frame) a) →
    hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr ∨
      ∀ a ∈ chain, Read (cut tr frame) a
```

`linked` says each consecutive pair has a nodeC parent and a child whose digest is one of that parent's children. The trace consistency, budget, chain links, full-log reads, and first cut read are hypotheses. The links and reads are local facts about a supplied chain, not restrictions imposed on an adversary; they have not been derived for the actual accepted-run cut. The proof applies the round 62 child lemma inductively. It does not recover committed values or discharge the execution hypotheses.

The model's nodeC layout matches the client extraction at 6e52deafce8, from source c88da9f6fbd: 0x12, left, 0xFF, right. The c00a8de6d66 call-graph check is lexical, not a Lean proof. Measured P is 1520 for transfer and 1524 for withdrawal. Fixtures and the devnet deploy remain outstanding, so this emission is not a pin of record. The real program and any bit figure are out of scope.

The focused compile and axiom audit are recorded in RR-KS-ROUND63-RECEIPTS.json; prior dependency objects were reused. Next derive the chain and its read/value relations from the accepted execution, complete parameterised cut recovery and compose terminal authentication. Then prove the terminal arm and the failure-or-collision transport, followed by campaign_D4 with capMax applied only to adversary reads. The deployed-verifier refinement remains paused. Landing check exits 0.

Status: target not yet established.
