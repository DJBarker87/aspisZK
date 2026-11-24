# RR-SALT round 63: online tree observation, partial

Proved: an online indexed tree has the same read sequence and root as the uninstrumented tree, for arbitrary leaf templates. Open: installing indexed stages in genR3I, campaign replay, terminal predicates, the joint satisfier, the terminal bound, RR_end_R3, and the size table. This is a model theorem, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances the model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorem

`AspisRRSalt63Replay.lean:19`:

```lean
theorem online_observation (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off : Nat) :
    let actual := eval K (online node family id leaf n i off)
    let plain := eval K (program node (fun j => (leaf j).address) n i)
    actual.1 = plain.1 ∧ actual.2.2 = plain.2
```

There are no propositional hypotheses. The leaf templates need not predict the oracle's answers: the online tree records the received answer. This establishes a single-tree observation, not equality of events or campaign executions; it does not establish correct root metadata in those events. No premise constrains adversarial submissions or queries.

## Ten-item list

1. Partial: online tree reads and root agree without a leaf-label hypothesis; campaign-wide label consistency remains open.
2. Partial: all-height stage validity; installation remains open.
3. Partial: stage consumer validity; campaign integration remains open.
4. Partial: online indexed tree; genR3I remains open.
5. Partial: single-tree observation replay; campaign submissions and answers replay remain open.
6. Open: same-instance inventory and visibility, including saved_exactR3 and installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND63-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped at item 4 before campaign installation: attach the computed root to the online events and integrate those stages into genR3I, then prove campaign replay and the nodeC consumer and terminal predicates. The terminal arm of step (2), saved_exactR3 score equality, inventory, satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
