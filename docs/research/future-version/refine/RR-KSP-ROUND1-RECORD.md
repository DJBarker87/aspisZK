# RR-KSP round 1

Proved a weaker model consequence of the existing nodeC failure result: failure above the clean threshold implies a targeted collision, a combined collision, or a charged-prefix read. The requested single-pass interface, its conditional proof, the separated averaged masses and the D4 campaign figure remain open. This advances the D4 campaign theorem; it does not establish it.

The old campaign consumes the pointwise `single_failure_le` comparison of the original-run extraction failure mass to the failure-or-collision mass for the experiment, then transports the collision and classifier-hit events into the campaign log. At nodeC the failure and collision masses must remain separate. The exact `SinglePassNodeC` interface was not established in this round; the charged-prefix membership below alone does not establish the classifier-hit event. The ask/honest split and its route mass remain open, so no numerical size for that route term is established.

## Model theorem

`AspisRR.RoundKSP1.failure_collision_or_read`, `lean/refine/AspisRRKSP1Failure.lean:15`, has the following full statement:

```lean
theorem failure_collision_or_read (D : LiteralByteProtocol.Decoder) (P : Prover)
    (H : Bytes → State) (iv : State) (Q : Nat)
    (budget : firstReads emptyTable (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ≤ Q)
    (failure : 1/(2:ℚ)^126 < AspisRR.RoundKS83.failureObservable (input (canon P) H).statement
      (AspisRR.RoundKS79.wordsFromRun AspisRR.RoundKS23.node D
        (view (eval H (HitMass.original D (decision separatedNode) (canon P)))))
      (eval H (HitMass.original D (decision separatedNode) (canon P))).2.2) :
    hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable
      (eval H (HitMass.original D (decision separatedNode) (canon P))).1 ∨
    BinCombinedMerkleCollision.Coll iv Q (eval H (HitMass.original D (decision separatedNode) (canon P))) ∨
    ∃ a, a ∈ (eval H (ChargePrefix.charged D P)).1.map Prod.fst
```

The first-read budget and the displayed failure threshold are the hypotheses; there is no restriction on submitted values or queried addresses. The result discards the bad-row and chain-equality information in `AspisRRKS93FailureRead.failure_has_charged_read`; it gives no bound on the mass of the read event. The first collision is the nodeC targeted event, the second is the combined collision event. No new numeric charge has been derived.

The next step is to establish the exact self-contained single-pass interface with the separated node decision, and to relate recovered words and the charged read to the campaign classifier hit. The pending recovery-at-row-31 and selected-word alignment obligations belong to lanes (a) and (b), respectively. Their precise statements have not been assumed here. The subsequent averaged separate masses and the ask/honest campaign bound remain to be proved.

This result concerns the nodeC model against the node-tag-20261123 emission recorded at 6e52deafce8; the lexical call-graph check at c00a8de6d66 is not a Lean proof. The emission is not a pin of record; fixtures and devnet deployment remain open. The measured P values are 1520 for transfer and 1524 for withdrawal. The real program and any bit figure are out of scope.

The first focused compile exited 1 due to an incompatible Lean toolchain; the second used the X20 toolchain and exited 0. The receipts give the source hash, revision, resource results, path list and axiom audit. Existing dependency objects were reused. The landing check exits 0.

Status: target not yet established.
