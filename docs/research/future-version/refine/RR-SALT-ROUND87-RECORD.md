# RR-SALT round 87: indexed commit and marker stages

Proved: an actual indexed commit identifies its stage and identifier, and an indexed commit and marker with a shared identifier belong to the same generated stage. Open: equality of the absolute stage offsets, cross-stage leaf coverage, whole-visit consumer, nodeC terminal transport, terminal mass, terminal satisfier, END endpoint and size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt87Visit.lean:18`:

```lean
theorem unshift_commit (stage : List SEvent) (off : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ stage.map (shiftEvent off)) :
    SEvent.commit t l v p c o ∈ stage
```

`AspisRRSalt87Visit.lean:26`:

```lean
theorem visit_commit_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (idx : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes)
    (hit : v.call.privateRun.eventAt idx = some (.commit t l value p c o)) :
    ∃ i, i < 3 * nAttempts D tape v.history ∧
      l.instanceId = stageId v.history.replies.length
        (stageState D tape v.history K 18 i ⟨0,0,0,[]⟩) ∧
      SEvent.commit t l value p c o ∈
        stageEntry D tape v.history K 18 (stageState D tape v.history K 18 i ⟨0,0,0,[]⟩)
```

`AspisRRSalt87SameStage.lean:17`:

```lean
theorem unshift_marker (stage : List SEvent) (off : Nat)
    (id : CommitmentId) (t : Tree) (n rootEvent : Nat) (root : State)
    (hit : SEvent.treeBuilt id t n rootEvent root ∈ stage.map (shiftEvent off)) :
    ∃ e, SEvent.treeBuilt id t n e root ∈ stage
```

`AspisRRSalt87SameStage.lean:26`:

```lean
theorem visit_commit_marker_same_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ stage ∈ RoundSalt82.visitStages D tape K v, ∃ before after before' after',
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      v.call.privateRun.events = before' ++ stage.map (shiftEvent before'.length) ++ after' ∧
      (stage.map (shiftEvent before.length))[j - before.length]? = some (.commit t l value p c o) ∧
      (stage.map (shiftEvent before'.length))[done - before'.length]? =
        some (.treeBuilt l.instanceId family height rootEvent root)
```

The event and membership hypotheses select observed data; they do not constrain adversarial submissions or queries. All other parameters are arbitrary. `unshift_commit` and `unshift_marker` invert the relevant shifted event constructors. `visit_commit_stage` identifies an indexed commit's occurrence and identifier. `visit_commit_marker_same_stage` identifies the generated stage shared by an indexed commit and marker; it does not establish that the two displayed prefixes have equal lengths or that the commit is in the marker's indexed build.

## Ten-item status

1. Partial: indexed commit identification and same-identifier stage; absolute offsets and coverage remain.
2. Partial: marker ordering established earlier; whole-visit coverage remains.
3. Partial: stage consumer established earlier; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay established earlier; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND87-RECEIPTS.json. Dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at equality of the underlying stage, before proving equality of its absolute occurrence offsets and leaf coverage. Next prove occurrence-offset uniqueness, then connect the local indexed build to the marker and assemble the consumer. NodeC terminal transport and the remaining items are open. Status: target not yet established.
