# RR-SALT round 56: stage marker coverage, partial

Proved: a completed address-parameterised stage has exactly one marker, and every marker in a nodeC stage has a valid indexed root given cache agreement and equality of advertised and computed roots. Open: leaf and node reverse coverage, the complete consumer, the indexed campaign and terminal obligations. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15 model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache and label receipts; campaign consistency open.
2. Partial: all-height stage validity and indexed receipts; campaign instance open.
3. Partial: universal stage-marker validity; leaf and node reverse coverage and complete consumer open.
4. Open: genR3I on nodeC.
5. Partial: fixture replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statements and scope

`AspisRRSalt56Marker.lean:16`:

```lean
theorem events_no_marker (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat)
    (id' : CommitmentId) (family' : Tree) (n' j : Nat) (root : State) :
    SEvent.treeBuilt id' family' n' j root ∉ events node family id leaf K n i off
```

`AspisRRSalt56Unique.lean:14`:

```lean
theorem completed_marker_unique (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n done : Nat)
    (id' : CommitmentId) (family' : Tree) (n' event : Nat) (root : State)
    (atEvent : (completed node family id leaf K n)[done]? =
      some (.treeBuilt id' family' n' event root)) :
    done = cellCount n ∧ id' = id ∧ family' = family ∧ n' = n ∧
      event = cellCount n - 1 ∧ root = value node leaf K n 0
```

`AspisRRSalt56StageMarker.lean:16`:

```lean
theorem stage_all_markers_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (root_eq : value nodeC (stageLeaf D tape h m y c id root K) K n 0 = root)
    (done : Nat) (id' : CommitmentId) (t : Tree) (n' event : Nat) (root' : State)
    (hit : (stageRun D tape h m y c id root K n).eventAt done =
      some (.treeBuilt id' t n' event root')) :
    ∃ b : Round50.TreeBuild n', b.event = event ∧ b.root = root' ∧
      valid nodeC x start (stageRun D tape h m y c id root K n) id' t root' 0 b ∧
      event < done
```

The first two statements are unconditional structural results. The third assumes `TableAgrees K start.table`, an initial cache agreement, and `root_eq`, the structural equality between the advertised and computed stage roots. Neither constrains adversary submissions or queries. The event occurrence `hit` identifies the marker being covered. The result is for a single model stage, not a campaign or source refinement.

## Validation and handoff

The X20 focused compiles and axiom audits are in RR-SALT-ROUND56-RECEIPTS.json; the committed path list is RR-SALT-ROUND16-LEAN-PATH.txt. Dependency objects were reused. Landing check exits 0.

Stopped in step (1): reverse leaf and node coverage and the complete nodeC consumer remain open. The terminal arm of step (2), installed-table score equality, campaign, joint satisfier, terminal bound, RR_end_R3 and size table are not established. Status: target not yet established.
