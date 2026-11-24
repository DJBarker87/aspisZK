# RR-SALT round 78: reverse visit-marker coverage

Proved: every event at an actual offset-aware nodeC visit belongs to a particular shifted completed stage, and every marker identifies such a stage, its absolute root pointer, computed value and a valid indexed tree. Open: whole-visit consumer, nodeC missing-label terminal transport, the terminal satisfier and quantitative END bounds. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorems

`AspisRRSalt78Coverage.lean:16`:

```lean
theorem appendShifted_reverse (es : List SEvent) (stages : List (List SEvent)) (e : SEvent)
    (hit : e ∈ appendShifted es stages) :
    e ∈ es ∨ ∃ stage ∈ stages, ∃ before after,
      appendShifted es stages = before ++ stage.map (shiftEvent before.length) ++ after ∧
      e ∈ stage.map (shiftEvent before.length)
```

`AspisRRSalt78Coverage.lean:36`:

```lean
theorem visit_event_reverse {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (e : SEvent)
    (hit : e ∈ v.call.privateRun.events) :
    ∃ (y : Yc) (c : State) (id : CommitmentId) (root : State) (before after : List SEvent),
      let stage := completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y c id root K) K 18
      stage ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩ ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      e ∈ stage.map (shiftEvent before.length)
```

`AspisRRSalt78Marker.lean:17`:

```lean
theorem shifted_marker_unique (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off : Nat)
    (id' : CommitmentId) (family' : Tree) (height' index : Nat) (root : State)
    (hit : SEvent.treeBuilt id' family' height' index root ∈
      (completed node family id leaf K height).map (shiftEvent off)) :
    id' = id ∧ family' = family ∧ height' = height ∧
      index = off + (cellCount height - 1) ∧ root = value node leaf K height 0
```

`AspisRRSalt78Marker.lean:34`:

```lean
theorem visit_marker_reverse {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (id' : CommitmentId) (family' : Tree) (height' index : Nat) (root' : State)
    (hit : SEvent.treeBuilt id' family' height' index root' ∈ v.call.privateRun.events) :
    ∃ (y : Yc) (c : State) (id : CommitmentId) (root : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y c id root K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      stage ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩ ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      id' = id ∧ family' = famT (stageFamily y) ∧ height' = 18 ∧
      index = before.length + (cellCount 18 - 1) ∧ root' = value nodeC leaf K 18 0 ∧
      valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
        (RoundSalt47.build nodeC leaf K 18 0 before.length)
```

The generic reverse theorem assumes only event membership. The visit results assume that the visit is in the campaign and the event is in that visit. These select observed objects and do not restrict adversary submissions or queries. The shifted-marker lemma assumes marker membership. All other parameters are arbitrary. The indexed validity uses the stage metadata root; the marker reports the computed root, and equality between those roots is not claimed here. The results do not establish the whole-visit consumer or a source-to-model refinement.

## Ten-item status

1. Partial: actual visit placement, reverse event coverage and received-answer consistency hold.
2. Partial: arbitrary visit markers identify an installed stage and a valid absolute-index tree; root attachment and complete consumer coverage remain.
3. Partial: whole-visit consumer remains.
4. Partial: offset-aware online installation exists; consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both arms' mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 receipts and individual axiom audits are in RR-SALT-ROUND78-RECEIPTS.json. Dependency objects and the committed path list RR-SALT-ROUND16-LEAN-PATH.txt were reused. The first marker compile and an earlier version of the coverage compile passed before the source changes; the final evidence is the two exit-0 compiles in the receipt. The intermediate visit proof timed out in elaboration and was restructured with local irreducibility before the successful compile. Landing check exits 0.

Stopped after reverse visit-marker coverage, before the whole-visit consumer and terminal transport. Next connect the selected stage's advertised and computed roots at the visit and lift leaf and node coverage across the shifted concatenation. The terminal event and its probability transport remain open. Status: target not yet established.
