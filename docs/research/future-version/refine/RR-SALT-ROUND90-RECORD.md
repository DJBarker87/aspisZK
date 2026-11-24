# RR-SALT round 90: visit completion-marker consumer

Proved: the completion-marker clause of the address-parameterised tree consumer holds at every nodeC campaign visit. Open: the saved-leaf and node-event clauses, the whole-visit consumer, nodeC terminal-event transport, the quantitative terminal arm, terminal satisfier, END endpoint and size table. This is a model theorem, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt90Marker.lean:17`: model theorem.

```lean
theorem visit_marker_consumer {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    ∀ done id t height rootEvent root,
      v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root) →
      ∃ b : Round50.TreeBuild height, b.event = rootEvent ∧ b.root = root ∧
        valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧ rootEvent < done
```

The visit membership selects an actual instrumented invocation and the event hypothesis selects an observed marker. Neither restricts adversarial submissions or queries. All other parameters are arbitrary. The theorem combines the previously established rooted marker witness and marker ordering; it does not prove the other clauses of `RoundSalt55.WellFormedTree`.

## Ten-item status

1. Partial: marker clause assembled; saved-leaf and node-event clauses remain.
2. Partial: marker ordering established; whole-visit coverage remains.
3. Partial: stage consumer established; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay established; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND90-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after the marker clause, before the whole-visit consumer. Next establish the node-event and saved-leaf clauses using absolute-index coverage, then assemble `RoundSalt55.WellFormedTree` and transport the nodeC terminal event. The quantitative terminal arm and size table remain undelivered. Status: target not yet established.
