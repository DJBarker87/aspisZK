# RR-SALT round 58: internal-node coverage, partial

Proved: reverse internal-node coverage for an address-parameterised generated subtree, its nodeC stage instance, and two-way coverage between nodeC stage node events and indexed receipts. Open: assembly of the complete consumer, the indexed campaign and terminal obligations. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache and label receipts; campaign consistency open.
2. Partial: all-height stage validity and indexed receipts; campaign instance open.
3. Partial: reverse node and leaf coverage and marker validity established; complete consumer open.
4. Open: genR3I on nodeC.
5. Partial: fixture stage replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statements and scope

`AspisRRSalt58Node.lean:14`:

```lean
theorem node_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (n i off j : Nat) (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : (events node family id leaf K n i off)[j]? =
      some (.buildNode id' t level index le re left right answer p c o)) :
    NodeReceipt.mk 0 (off+j) id' t level index left right ∈
      (RoundSalt47.build node leaf K n i off).nodes 0 id family i
```

`AspisRRSalt58StageNode.lean:16`:

```lean
theorem stage_node_in_build (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n j : Nat) (id' : CommitmentId) (t : Tree)
    (level index le re : Nat) (left right answer : State) (p flag : Bool)
    (o : State × List Bytes)
    (hit : (stageRun D tape h m y c id root K n).eventAt j =
      some (.buildNode id' t level index le re left right answer p flag o)) :
    NodeReceipt.mk 0 j id' t level index left right ∈
      (RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K)
        K n 0 0).nodes 0 id (famT (stageFamily y)) 0
```

`AspisRRSalt58NodeCoverage.lean:15`:

```lean
theorem stage_node_coverage (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (j : Nat) (id' : CommitmentId) (t : Tree) (level index : Nat) (left right : State) :
    (∃ le re answer p flag o, (stageRun D tape h m y c id root K n).eventAt j =
      some (.buildNode id' t level index le re left right answer p flag o)) ↔
    NodeReceipt.mk 0 j id' t level index left right ∈
      (RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K)
        K n 0 0).nodes 0 id (famT (stageFamily y)) 0
```

The `labels` hypothesis is oracle agreement for each generated leaf, used to identify the indexed children's roots with the values in events; the nodeC stage discharges it from stage leaf metadata. The event occurrence identifies an event, and `agree` asserts agreement of the starting cache with the oracle. These hypotheses do not restrict adversary submissions or queries. The equivalence concerns one completed model stage, not a campaign or source refinement.

## Validation and handoff

The X20 focused compiles and axiom audits are in RR-SALT-ROUND58-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1), after reverse internal-node coverage: assemble the complete nodeC consumer, then establish genR3I and the downstream consumer and terminal predicates. The terminal arm of step (2), installed-table score equality, campaign, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
