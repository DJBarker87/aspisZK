# RR-SALT round 57: reverse leaf coverage, partial

Proved: every commit event in an address-parameterised generated subtree belongs to the corresponding indexed build's leaves; in particular this holds for every commit in a completed nodeC stage. Open: reverse node coverage, the complete consumer, genR3I and the downstream terminal obligations. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: fixture cache and label receipts; campaign consistency open.
2. Partial: all-height stage validity and indexed receipts; campaign instance open.
3. Partial: reverse stage leaf coverage established; reverse node coverage and complete consumer open.
4. Open: genR3I on nodeC.
5. Partial: fixture stage replay; campaign replay open.
6. Open: same-instance inventory and visibility.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statements and scope

`AspisRRSalt57Leaf.lean:15`:

```lean
theorem commit_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : (events node family id leaf K n i off)[j]? = some (.commit t l v p c o)) :
    (off+j,l) ∈ (RoundSalt47.build node leaf K n i off).leaves
```

`AspisRRSalt57StageLeaf.lean:17`:

```lean
theorem stage_commit_in_build (D : R3Data) (tape : RTape) (h : History)
    (m : Nat) (y : Yc) (c : State) (id : CommitmentId) (root : State)
    (K : Bytes → State) (n j : Nat) (t : Tree) (l : Leaf) (v : State)
    (p flag : Bool) (o : State × List Bytes)
    (hit : (stageRun D tape h m y c id root K n).eventAt j =
      some (.commit t l v p flag o)) :
    (j,l) ∈ (RoundSalt47.build nodeC (stageLeaf D tape h m y c id root K)
      K n 0 0).leaves
```

The only hypotheses are the indicated occurrence of a commit event; neither result constrains submissions or queries. The subtree result accounts for the absolute offset. These results do not establish node coverage or the complete consumer.

## Validation and handoff

The X20 focused compiles and axiom audits are in RR-SALT-ROUND57-RECEIPTS.json; the committed search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in step (1): next prove reverse internal-node coverage and assemble the complete nodeC consumer. The terminal arm of step (2), installed-table score equality, campaign, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
