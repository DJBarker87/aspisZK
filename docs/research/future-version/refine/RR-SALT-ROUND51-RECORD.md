# RR-SALT round 51: nodeC root receipt and height-one validity, partial

Proved: the completed generated tree has its root event at the indexed position; a nodeC stage fixture has the indexed root event, root value and cached node answer; and its height-one indexed candidate is valid. Open: arbitrary-height recursive validity, the downstream consumer and terminal predicates, the actual indexed campaign, terminal satisfier and bound, RR_end_R3 and the size table. These are model helpers, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache consistency and received labels; actual campaign consistency remains open.
2. Partial: nodeC validity through height one; arbitrary-height recursive validity remains open.
3. Partial: marker and root receipt for a fixture; consumer validity and coverage remain open.
4. Open: construct genR3I with the nodeC indexed tree and actual family and attempt salt.
5. Partial: fixture stage replay; campaign replay remains open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: compose RR_end_R3.
10. Open: derive the requested size table from the END bound.

## Statements and scope

All statements are universally quantified model theorems. The only hypothesis `agree` says the starting cache agrees with the complete oracle; it is a fixture execution-consistency condition, not a condition on adversary submissions or queries. The root receipt is not the downstream terminal arm. The height-one result covers both child leaves and their parent, but does not establish arbitrary-height validity or a campaign visit.

`AspisRRSalt51Root.lean:17`:

```lean
theorem completed_root (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) :
    (completed node family id leaf K n)[cellCount n - 1]? =
      some (rootEvent node family id leaf K n 0 0)
```

`AspisRRSalt51Root.lean:25`:

```lean
theorem stage_root_receipt (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n : Nat) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    let family := famT (stageFamily y)
    let b := RoundSalt47.build nodeC leaf K (n+1) 0 0
    (stageRun D tape h m y c id root K (n+1)).eventAt b.event =
      some (rootEvent nodeC family id leaf K (n+1) 0 0) ∧
    b.root = value nodeC leaf K (n+1) 0 ∧
    receivedAt nodeC x start (stageRun D tape h m y c id root K (n+1)) b.event
      (nodeC (value nodeC leaf K n 0) (value nodeC leaf K n 1))
      (value nodeC leaf K (n+1) 0) = value nodeC leaf K (n+1) 0
```

`AspisRRSalt51HeightOne.lean:16`:

```lean
theorem stage_height_one_valid (D : R3Data) (tape : RTape) (h start : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (x : Public) (agree : TableAgrees K start.table) :
    let leaf := stageLeaf D tape h m y c id root K
    valid nodeC x start (stageRun D tape h m y c id root K 1)
      id (famT (stageFamily y)) root 0 (RoundSalt47.build nodeC leaf K 1 0 0)
```

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements and axiom outputs are in RR-SALT-ROUND51-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped within step (1): lift child event lookups to absolute indices in the completed run and prove arbitrary-height recursive validity, then establish coverage and transport the downstream consumer and terminal arm. The installed-table score equality, terminal bound, RR_end_R3 and requested size table remain open. Status: target not yet established.
