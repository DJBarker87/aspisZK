# RR-SALT round 76: stage placement and absolute-index validity

Proved: each completed stage in an actual nodeC visit is placed at its absolute offset in the concatenated events, and its constructed tree is valid at that offset. The two round 75 recursion settings are declaration-scoped. Open: marker coverage, the parameterised consumer and nodeC terminal transport, the joint satisfier, event-mass bounds, RR_end_R3 and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorems

The declarations are model theorems. Typed parameters are arbitrary. The visit hypothesis selects an actual campaign visit; the stage membership hypothesis selects a completed stage from that visit's stage list. Neither constrains adversary submissions or queries.

`AspisRRSalt76Placement.lean:16`:

```lean
theorem appendShifted_prefix (es : List SEvent) (stages : List (List SEvent)) :
    ∃ suffix, appendShifted es stages = es ++ suffix
```

The accumulator is a prefix of the final event list.

`AspisRRSalt76Placement.lean:24`:

```lean
theorem appendShifted_placement (es : List SEvent) (stages : List (List SEvent))
    (stage : List SEvent) (mem : stage ∈ stages) :
    ∃ before after, appendShifted es stages =
      before ++ stage.map (shiftEvent before.length) ++ after
```

The membership hypothesis selects a stage; the shift equals its actual preceding event count.

`AspisRRSalt76Placement.lean:39`:

```lean
theorem visit_stage_placement {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (stage : List SEvent)
    (mem : stage ∈ stageLists D tape v.history K 18
      (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) :
    ∃ before after, v.call.privateRun.events =
      before ++ stage.map (shiftEvent before.length) ++ after
```

This identifies the stage's placement in the actual visit, not merely in an isolated stage run.

`AspisRRSalt76Validity.lean:19`:

```lean
theorem visit_stage_valid {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (mem : completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history m y c id root K) K 18 ∈
        stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩) :
    ∃ before after,
      v.call.privateRun.events = before ++
        (completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history m y c id root K) K 18).map
            (shiftEvent before.length) ++ after ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC (stageLeaf D tape v.history m y c id root K) K 18 0 before.length)
```

Leaf metadata and received-answer agreement are discharged. This establishes validity for a selected completed stage, not marker coverage or whole-run consumer validity.

## Ten-item status

1. Partial: actual visit placement and received-answer consistency hold.
2. Partial: absolute-index validity holds for a selected completed stage; marker coverage remains.
3. Partial: whole-run consumer and coverage remain.
4. Partial: offset-aware online installation and public replay exist; consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both arms' mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compile receipts, including the two scoped round 75 changes, are in RR-SALT-ROUND76-RECEIPTS.json; the committed path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. The two generic list lemmas have axiom audit `[propext]`; the visit theorems and both round 75 theorems have `[propext, Classical.choice, Quot.sound]`. Landing check exits 0.

Stopped after actual-visit stage validity, before marker coverage. Next establish marker lookup and all-event coverage, then parameterise the consumer and transport the terminal event. Status: target not yet established.
