# RR-SALT round 81: ordered stage markers

Proved: every constructed stage at an actual nodeC installed-campaign visit has a valid absolute-index tree and a completion marker after its root event. Open: the whole-visit consumer, arbitrary marker-occurrence ordering, missing-label terminal transport and mass, joint terminal satisfier, END endpoint, and complete size table. This is a model theorem, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorem

`AspisRRSalt81Marker.lean:21`:

```lean
theorem visit_stage_ordered_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (stage : List SEvent)
    (mem : stage ∈ stageLists D tape v.history K 18
      (3 * nAttempts D tape v.history) ⟨0,0,0,[]⟩) :
    ∃ (id : CommitmentId) (t : Tree) (root : State) (b : Round50.TreeBuild 18) (done : Nat),
      b.root = root ∧ valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧
      b.event < done ∧ v.call.privateRun.eventAt done = some (.treeBuilt id t 18 b.event root)
```

The visit and stage membership hypotheses select an actual visit and a constructed stage. They impose no restriction on adversarial submissions or queries. All data, tapes, campaigns, decoders, and oracles are arbitrary. This existential witness need not identify a particular arbitrary marker occurrence, and does not establish cross-stage leaf coverage or the whole-visit consumer.

## Ten-item status

1. Partial: visit placement, reverse event coverage, received-answer consistency, and rooted stages.
2. Partial: each constructed stage has an ordered marker witness; arbitrary marker-occurrence ordering remains.
3. Partial: stage consumer and rooted visit witnesses; global leaf and node coverage remain.
4. Partial: offset-aware installation and public replay; whole-visit consumer attachment remains.
5. Done at the public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND81-RECEIPTS.json. Dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped within whole-visit consumer assembly, after constructing ordered witnesses for selected stages. Next identify the stage containing an arbitrary marker at its actual event index, prove marker ordering there and establish same-instance cross-stage leaf coverage. Then transport the missing-label terminal event to the parameterised verifier. Status: target not yet established.
