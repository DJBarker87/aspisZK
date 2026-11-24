# RR-SALT round 91: shifted node receipts

Proved: a node event in a shifted completed stage has an absolute-index receipt in that stage's indexed build. Open: the visit-level node witness and saved-leaf clause, the whole-visit consumer, nodeC terminal-event transport, the quantitative terminal arm, terminal satisfier, END endpoint and size table. This is a model theorem, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt91Node.lean:16`: model theorem.

```lean
theorem shifted_node_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State)
    (labels : ∀ i, (leaf i).label = K (leaf i).address)
    (height off j : Nat) (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.buildNode id' t level index le re left right answer p c o)) :
    NodeReceipt.mk 0 (off+j) id' t level index left right ∈
      (RoundSalt47.build node leaf K height 0 off).nodes 0 id family 0
```

The `labels` hypothesis supplies the stage leaves' oracle answers, as required by the existing build-node receipt theorem; it is established for the constructed stage by `stage_leaf_metadata`. The `hit` hypothesis selects an observed event in the generated stage. Neither constrains adversarial submissions or queries. This theorem does not identify the stage of a campaign visit or prove that the receipt belongs to the consumer's marker-selected build.

## Ten-item status

1. Partial: marker clause and shifted node receipt bridge established; saved-leaf and visit-level node-event clauses remain.
2. Partial: marker ordering established; whole-visit coverage remains.
3. Partial: stage consumer established; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay established; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND91-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at the shifted-stage node receipt, before the visit-level node clause and whole-visit assembly. Next identify the stage at an arbitrary node event and relate its absolute marker and valid build, then assemble with the saved-leaf and marker clauses. The terminal transport, quantitative terminal arm and size table remain undelivered. Status: target not yet established.
