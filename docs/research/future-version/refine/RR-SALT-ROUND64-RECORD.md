# RR-SALT round 64: attaching the computed root, partial

Proved: a buffered online tree attaches its computed root to leaf events, appends a marker carrying that root, and preserves the tree's reads and result. Open: campaign installation and replay, downstream terminal predicates, the joint satisfier, the terminal bound, RR_end_R3, and the size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt64Root.lean:22`:

```lean
theorem attachRoot_commit (root : State) (e : SEvent) (t : Tree) (l : Leaf)
    (v : State) (p c : Bool) (o : State × List Bytes)
    (h : attachRoot root e = .commit t l v p c o) : l.root = root
```

The hypothesis identifies an output of the metadata transformation; it places no condition on adversarial submissions or queries. This establishes metadata of a transformed commit, not consumer validity.

`AspisRRSalt64Root.lean:37`:

```lean
theorem rootedStage_observation (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n : Nat) :
    let actual := eval K (rootedStage node family id leaf n)
    let plain := eval K (program node (fun j => (leaf j).address) n 0)
    actual.1 = plain.1 ∧ actual.2.2 = plain.2
```

There are no propositional hypotheses. The stage buffers online events and attaches its returned root after execution, so leaf templates need not predict the oracle's answers or the root. This gives a single-tree observation, not equality of campaign submissions or an installed consumer theorem.

## Ten-item list

1. Partial: online tree reads and root agree without a label-prediction premise; campaign-wide label consistency remains open.
2. Partial: all-height stage validity exists; installation remains open.
3. Partial: stage consumer validity exists; campaign integration remains open.
4. Partial: buffered online stage now attaches its computed root; genR3I remains open.
5. Partial: single-tree observation replay; campaign submissions and answers replay remain open.
6. Open: same-instance inventory and visibility, including saved_exactR3 and installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND64-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 4 before campaign installation: integrate the buffered stage into genR3I, prove campaign replay, and connect its events to the nodeC consumer. The terminal arm, saved_exactR3 score equality, inventory, satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
