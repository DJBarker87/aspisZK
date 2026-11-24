# RR-SALT round 55: consumer interface, partial

Proved: the whole-tree consumer predicate is parameterised by the node-address function and specialises exactly to the existing consumer at the old address. A nodeC stage supplies its marker witness when its advertised root equals its computed root. Open: reverse event coverage, the complete nodeC consumer, downstream terminal predicates, the indexed campaign, the joint terminal satisfier, terminal bound, RR_end_R3 and size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache and label receipts; campaign consistency open.
2. Partial: all-height nodeC stage validity and indexed receipts; campaign instance open.
3. Partial: parameterised whole-tree predicate, old-address equivalence and conditional nodeC marker witness; reverse coverage and complete consumer instance open.
4. Open: construct genR3I on the nodeC indexed tree.
5. Partial: fixture stage replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the requested size table from the END bound.

## Statements and scope

`AspisRRSalt55Consumer.lean:29`:

```lean
theorem wellFormedTree_old (x : Public) (h : History) (r : SRun) :
    WellFormedTree Fixed.nodeAddress x h r ↔ Round50.WellFormedTree x h r
```

The parameterised predicate retains all three clauses of `Round50.WellFormedTree`, replacing only indexed validity with the address-parameterised validity of round 48. This theorem is unconditional; it does not establish the predicate for any execution.

`AspisRRSalt55Marker.lean:17`:

```lean
theorem stage_marker_witness (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table)
    (root_eq : value nodeC (stageLeaf D tape h m y c id root K) K n 0 = root) :
    ∃ b : Round50.TreeBuild n,
      b.event = cellCount n - 1 ∧ b.root = root ∧
      valid nodeC x start (stageRun D tape h m y c id root K n)
        id (famT (stageFamily y)) root 0 b ∧ b.event < cellCount n ∧
      (stageRun D tape h m y c id root K n).eventAt (cellCount n) =
        some (.treeBuilt id (famT (stageFamily y)) n b.event root)
```

`agree` requires the initial cache to agree with the complete oracle, as in round 53. `root_eq` is a structural connection between the stage's advertised root and computed root; it is not established for the campaign here. Neither condition constrains adversary submissions or queries. The theorem supplies one marker witness; it does not establish the universal marker clause or leaf and node coverage.

## Validation and handoff

The focused X20 compiles and axiom audits are in RR-SALT-ROUND55-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1): reverse event-to-build coverage and full nodeC consumer remain open. The terminal arm of step (2) was not established. The installed-table score equality, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
