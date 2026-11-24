# RR-SALT round 77: visit stage marker placement

Proved: a selected completed stage at an actual offset-aware nodeC campaign visit has a valid absolute-index tree and its completion marker at the absolute event position; every stage-list entry has completed-stage form. Open: arbitrary-marker reverse coverage, whole-visit consumer, nodeC terminal transport and the remaining composition and quantitative obligations. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorems

`AspisRRSalt77Marker.lean:18`:

```lean
theorem visit_stage_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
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
        (RoundSalt47.build nodeC (stageLeaf D tape v.history m y c id root K) K 18 0 before.length) ∧
      v.call.privateRun.eventAt (before.length + cellCount 18) =
        some (.treeBuilt id (famT (stageFamily y)) 18
          (before.length + (cellCount 18 - 1))
          (value nodeC (stageLeaf D tape v.history m y c id root K) K 18 0))
```

The visit hypothesis selects an actual visit and the membership hypothesis selects a completed stage. They do not constrain adversary submissions or queries. The marker contains the computed value, while validity is stated for the stage's root parameter; this does not establish equality of those roots or universal marker coverage.

`AspisRRSalt77Stages.lean:16`:

```lean
theorem stage_list_shape (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (es : List SEvent)
    (mem : es ∈ stageLists D tape h K height k y) :
    ∃ (y' : Yc) (c : State) (id : CommitmentId) (root : State),
      es = completed nodeC (famT (stageFamily y')) id
        (stageLeaf D tape h h.replies.length y' c id root K) K height
```

The only proposition hypothesis is membership in the stage list. This identifies the form of every entry, without establishing reverse coverage of arbitrary events.

## Ten-item status

1. Partial: actual visit placement and received-answer consistency hold.
2. Partial: selected-stage absolute validity and marker placement hold; reverse marker coverage remains.
3. Partial: whole-run consumer and coverage remain.
4. Partial: offset-aware online installation and public replay exist; consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both arms' mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compile receipts are in RR-SALT-ROUND77-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects and round 76's scoped round 75 compile receipts were reused. Each new theorem has axiom audit `[propext, Classical.choice, Quot.sound]`. Landing check exits 0.

Stopped after selected-stage marker placement and stage-list shape, before arbitrary-marker coverage and terminal transport. Next prove reverse marker lookup through the shifted concatenation and connect the computed and advertised roots for each installed stage. Status: target not yet established.
