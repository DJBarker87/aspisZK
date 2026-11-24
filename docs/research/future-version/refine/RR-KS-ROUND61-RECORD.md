# RR-KS round 61: nodeC cut chronology

Proved a local model lemma carrying the nodeC child-ordering event into the first-commitment cut. Actual-cut recovery, terminal authentication of the recovered values, single-pass transport, and the D4 campaign theorem remain open. Obligation advanced: the D4 campaign theorem at nodeC.

`AspisRR.RoundKS61.child_in_cut_or_collision` (`lean/refine/AspisRRKS61Cut.lean:12`):

```lean
theorem child_in_cut_or_collision (iv : State) (H : Bytes → State)
    (tr : List (Bytes × State)) (Q : Nat)
    (consistent : ∀ q ∈ tr, q.2 = H q.1)
    (budget : firstReads emptyTable tr ≤ Q)
    (frame a : Bytes) (l r : State) (j : Fin 2)
    (childRead : Read tr a)
    (nodeInCut : Read (BinRawByteCutRecovery.cut tr frame) (AspisRR.RoundKS9.nodeC 255 l r))
    (childValue : H a = if j = 0 then l else r) :
    hitsBad (AllAddressCollision.bad iv AspisRR.RoundKS60.nodeCTarget Q) emptyTable tr ∨
      Read (BinRawByteCutRecovery.cut tr frame) a
```

The consistent trace and first-read budget are the existing recovery conditions. The child-read, node-in-cut and child-value hypotheses identify the local edge whose propagation is established; they are not discharged for an accepted run here. The conclusion gives either the round 60 collision event or membership of the child read in the cut. This is a model theorem, not source refinement or complete recovery. The event has the previously established collision mass 6 Q² / 2²⁵⁶; Q counts total reads. No restriction on an adversary is asserted.

The next step is induction over the parameterised recorded node table to construct the actual cut path, then combine rounds 28, 29, 40 and 48. The single-pass failure-or-collision transport and campaign theorem with capMax charged only to adversary reads remain open. No campaign figure is claimed. Deployed-verifier refinement is paused; the real program and any bit figure are out of scope.

The model concerns nodeC as in the item-29 client extraction `6e52deafce8` from `c88da9f6fbd`: binary nodes use 0x12 || left || 0xFF || right. The lexical call-graph check `c00a8de6d66` is not a Lean proof. The measured P is 1520 for transfer and 1524 for withdrawal. Fixtures and the devnet deployment remain outstanding; this extraction is not a pin of record.

Compile evidence is in `RR-KS-ROUND61-RECEIPTS.json`; the unchanged dependency objects were reused. landing check exits 0.

Status: target not yet established.
