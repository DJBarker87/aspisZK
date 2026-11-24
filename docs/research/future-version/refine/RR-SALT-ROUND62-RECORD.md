# RR-SALT round 62: online indexed stage, partial

Proved: a node-address-parameterised online tree constructs indexed events from the answers it receives and replays the original tree's reads and result; a nodeC stage appends the completion marker and replays the corresponding completed stage. Open: installing these events in the campaign, campaign replay, the downstream terminal predicates and the joint terminal satisfier. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15's model transport needed for obligation 13; neither is closed.

## Ten-item list

1. Partial: the online tree records received leaf labels; campaign-wide label consistency remains open.
2. Partial: all-height stage validity from round 53; installation in the campaign remains open.
3. Partial: stage consumer validity is known for the constructed stage; campaign integration remains open.
4. Partial: online indexed tree and marker-bearing nodeC stage; genR3I remains open.
5. Partial: single-stage reads and result replay; campaign submissions and answers replay remain open.
6. Open: same-instance inventory and visibility, including the installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: END size table.

## Statements and scope

`AspisRRSalt62Online.lean:28`:

```lean
theorem online_eval (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (x : Public)
    (labels : ∀ i, (leaf i).label = K (leaf i).address) (n i off : Nat) :
    eval K (online node family id leaf n i off) =
      ((eval K (program node (fun j => (leaf j).address) n i)).1,
       (events node family id leaf K n i off, value node leaf K n i))
```

`labels` relates the comparison templates to the oracle; the online program replaces each leaf label with the received answer. The node function, oracle, templates, family, indices and height are arbitrary. This theorem describes a single tree and neither installs it into a campaign nor constrains adversarial queries.

`AspisRRSalt62Stage.lean:23`:

```lean
theorem onlineStage_eval (D : R3Data) (tape : RTape) (h : History) (m : Nat) (y : Yc)
    (c : State) (id : CommitmentId) (root : State) (K : Bytes → State) (n : Nat) (x : Public) :
    eval K (onlineStage D tape h m y c id root K n) =
      ((eval K (program nodeC (addrC D tape h m y c) n 0)).1,
       (completed nodeC (famT (stageFamily y)) id (stageLeaf D tape h m y c id root K) K n,
        (eval K (program nodeC (addrC D tape h m y c) n 0)).2))
```

There are no propositional hypotheses. The supplied root is metadata, not proved here to equal the actual tree result; the stage template also takes the complete oracle. The marker records the actual returned root. Thus this theorem is not yet an online campaign instrumented without future information. The previous round's computed-root result provides a candidate for the root, but its actual installation and transport remain to be proved.

## Validation and handoff

Focused X20 compiles and axiom audits are recorded in RR-SALT-ROUND62-RECEIPTS.json; the search path is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped in item 4 at a single online nodeC stage. Next remove dependence on supplied future root and complete-oracle templates by attaching root metadata after the tree finishes, integrate the stages into genR3I, and prove campaign replay and consumer/terminal predicates. The terminal arm of step (2), saved_exactR3 score equality, inventory, joint satisfier, terminal bound, RR_end_R3 and size table remain open. Status: target not yet established.
