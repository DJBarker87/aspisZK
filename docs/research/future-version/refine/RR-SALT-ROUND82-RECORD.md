# RR-SALT round 82: named visit interface

Proved: the named nodeC campaign visits and their named stage lists have the existing event decomposition and ordered-stage-marker property. Open: identification of an arbitrary marker at its actual index, same-instance cross-stage coverage, the whole-visit consumer, terminal transport and its mass, the joint satisfier, END endpoint and size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances the model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt82Visit.lean:16` defines `visits D tape C dec K` as the nodeC installed campaign's visits. Line 21 defines `visitStages D tape K v` as the constructed stage list for that invocation.

`AspisRRSalt82Visit.lean:25`:

```lean
theorem visit_events {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ visits D tape C dec K) :
    v.call.privateRun.events = appendShifted [] (visitStages D tape K v)
```

`AspisRRSalt82Visit.lean:31`:

```lean
theorem stage_ordered_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ visits D tape C dec K) (stage : List SEvent)
    (mem : stage ∈ visitStages D tape K v) :
    ∃ (id : CommitmentId) (t : Tree) (root : State) (b : Round50.TreeBuild 18) (done : Nat),
      b.root = root ∧ valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧
      b.event < done ∧ v.call.privateRun.eventAt done = some (.treeBuilt id t 18 b.event root)
```

The hypotheses select an actual visit and a constructed stage; they do not constrain adversarial submissions or queries. These restate rounds 74 and 81 through the named interface, without proving that the witness is a specified marker occurrence or establishing whole-visit coverage.

## Ten-item status

1. Partial: named visit and stage-list interface; actual-index marker identification remains.
2. Partial: ordered marker for each selected stage; arbitrary occurrence ordering remains.
3. Partial: stage consumer and rooted visit witnesses; same-instance cross-stage coverage and whole-visit assembly remain.
4. Partial: offset-aware installation and public replay; whole-visit consumer attachment remains.
5. Done at the public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND82-RECEIPTS.json; dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after naming the visit and stage expressions and giving their event and ordered-marker characteristics. Next identify the stage containing a specified marker at its actual event index, then prove same-instance cross-stage leaf coverage and assemble the whole-visit consumer. The terminal arm and size table remain undelivered. Status: target not yet established.
