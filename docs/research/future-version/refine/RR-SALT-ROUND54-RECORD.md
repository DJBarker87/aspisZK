# RR-SALT round 54: indexed receipts on nodeC, partial

Proved: indexed leaves and nodes of a valid address-parameterised consumer build have corresponding structured events; indexed leaves carry the cached-or-fallback label equation. These results apply to the nodeC stage at every height. Open: reverse event-to-build coverage, the downstream terminal predicates, the indexed campaign, the joint terminal satisfier, the terminal bound, RR_end_R3 and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache and label receipts; campaign consistency open.
2. Partial: all-height nodeC stage validity and indexed receipts; campaign instance open.
3. Partial: stage marker and build-to-event receipts; reverse leaf and node coverage open.
4. Open: construct genR3I on the nodeC indexed tree.
5. Partial: fixture stage replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the requested size table from the END bound.

## Statements and scope

`AspisRRSalt54Coverage.lean:15`:

```lean
theorem covered_leaf_receipt (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : Round50.TreeBuild n) (i j : Nat) (l : Leaf)
    (good : valid node x h r id t root i b) (member : (j,l) ∈ b.leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v p c o, r.eventAt j = some (.commit t l v p c o) ∧
        receivedAt node x h r j l.address v = l.label
```

`AspisRRSalt54Coverage.lean:36`:

```lean
theorem covered_node_event (node : NodeAddress) (x : Public) (h : History) (r : SRun)
    (k : Nat) (id : CommitmentId) (t : Tree) (root : State) {n : Nat}
    (b : Round50.TreeBuild n) (i : Nat) (q : NodeReceipt)
    (good : valid node x h r id t root i b) (member : q ∈ b.nodes k id t i) :
    q.call = k ∧ ∃ le re v p c o,
      r.eventAt q.event = some (.buildNode q.instanceId q.tree q.level q.index le re
        q.left q.right v p c o)
```

`AspisRRSalt54Coverage.lean:55`:

```lean
theorem stage_leaf_receipt (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (j : Nat) (l : Leaf)
    (member : (j,l) ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape h m y c id root K) K n 0 0).leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ v pole flag origin, (stageRun D tape h m y c id root K n).eventAt j =
        some (.commit (famT (stageFamily y)) l v pole flag origin) ∧
        receivedAt nodeC x start (stageRun D tape h m y c id root K n)
          j l.address v = l.label
```

`AspisRRSalt54Coverage.lean:70`:

```lean
theorem stage_node_event (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (q : NodeReceipt)
    (member : q ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape h m y c id root K) K n 0 0).nodes 0 id (famT (stageFamily y)) 0) :
    q.call = 0 ∧ ∃ le re v pole flag origin,
      (stageRun D tape h m y c id root K n).eventAt q.event =
        some (.buildNode q.instanceId q.tree q.level q.index le re q.left q.right v pole flag origin)
```

The generic theorems assume `good`, validity of the same indexed build in the same run, and `member`, membership of the indexed receipt in that build. They prove only the stated build-to-event direction; they do not show that every event belongs to the build. The stage theorems derive `good` from round 53 and assume `agree`, agreement of the initial cache with the complete oracle, plus receipt membership. These are conditions on the model execution and indexed tree, not restrictions on adversarial submissions or queries. No hypothesis is discharged for an indexed campaign here, and no source-to-model refinement or probability bound is claimed.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND54-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1), at build-to-event coverage. The converse coverage, downstream consumer and terminal predicates, step (2)'s terminal arm, and the concrete campaign remain open. In particular, the existing fixture's root metadata must be connected to the computed root when establishing the complete consumer predicate. The installed-table score equality, joint satisfier, bound, RR_end_R3 and size table remain open. Status: target not yet established.
