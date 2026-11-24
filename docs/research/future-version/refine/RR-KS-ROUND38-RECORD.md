# RR-KS round 38: value equality and traces, partial

Proved a model-level counterexample showing that equal digest-program values do not determine their oracle traces. Open: a trace-preserving reification of the emitted loop body, its loop invariant and deployed-verifier NodeTagSeparated, nodeC cut recovery, word alignment, failure-or-collision transport, and the campaign figure. This advances the D4 campaign theorem obligation by identifying a necessary trace-preservation step. The real program and any bit figure are out of scope.

The target is the item-29 pin of record: source 3f7ef8d44b9, on-chain emission caeba5ecb92, X20-packaged at 14bd4af052e; devnet run 7b passed. The call-graph check c00a8de6d66 is lexical, not a Lean proof. The measured P is 1520 for transfer and 1524 for withdrawal.

`AspisRR.RoundKS38.same_value_different_trace` (lean/refine/AspisRRKS38Trace.lean:10):

```lean
theorem same_value_different_trace (H : Oracle) (left right : Slice U8) :
    (nodeCall left right).run (dig H) =
      (DigCode.done (bytesOf (H (flatten (parts left right))))).run (dig H) ∧
    DigCode.trace H (nodeCall left right) ≠
      DigCode.trace H (DigCode.done (bytesOf (H (flatten (parts left right)))))
```

There are no propositional hypotheses. For every oracle and pair of slices, the round-32 one-read node program and a no-read program have equal values and unequal traces. This is a counterexample to inferring trace equality from value equality alone; it is not a counterexample to node separation or to a correctly constructed operational trace. It does not establish that the no-read program implements the emitted code. The earlier branch results provide value equalities and separate traces, so a proof exposing the emitted bind structure is still required before induction over the loop can attach the invariant.

The focused compile and axiom audit are in `RR-KS-ROUND38-RECEIPTS.json`; the search path is in `RR-KS-ROUND38-LEAN-PATH.txt`. Earlier compiled dependencies were reused. landing check exits 0.

Stopped within item 1: trace-preserving body reification, failure-prefix coverage and loop induction remain. Item 2's terminal arm and item 3 were not reached. No nodeC recovery, campaign transport, or campaign figure is claimed.

Status: target not yet established.
