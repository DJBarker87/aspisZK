# RR-SALT round 92: visit-level node stage and receipt

Proved: each node event at a nodeC campaign visit has a specific completed stage, an absolute-index receipt and a valid marker-selected build. Open: the saved-leaf clause, whole-visit consumer, nodeC terminal transport, quantitative terminal arm, terminal satisfier, END endpoint and size table. This is a model theorem, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt92Node.lean:17`: model theorem.

```lean
theorem visit_node_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j : Nat) (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : v.call.privateRun.eventAt j = some (.buildNode id t level index le re left right answer p c o)) :
    ∃ (y : Yc) (mid : State) (id' : CommitmentId) (root : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y mid id' root K
      let stage := completed nodeC (famT (stageFamily y)) id' leaf K 18
      stage ∈ RoundSalt82.visitStages D tape K v ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      before.length ≤ j ∧
      (stage.map (shiftEvent before.length))[j - before.length]? =
        some (.buildNode id t level index le re left right answer p c o) ∧
      NodeReceipt.mk 0 j id t level index left right ∈
        (RoundSalt47.build nodeC leaf K 18 0 before.length).nodes 0 id' (famT (stageFamily y)) 0
```

The visit hypothesis selects an actual invocation; the event hypothesis selects an observed node. Neither restricts adversarial submissions or queries. The theorem identifies a stage and receipt at the same offset, but does not yet establish that its build supplies the consumer's valid marker witness.

`AspisRRSalt92Identity.lean:16`: model theorem.

```lean
theorem events_node_identity (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height i off : Nat)
    (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.buildNode id' t level index le re left right answer p c o ∈
      events node family id leaf K height i off) : id' = id ∧ t = family
```

`AspisRRSalt92Consumer.lean:18`: model theorem.

```lean
theorem shifted_node_identity (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off j : Nat)
    (id' : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.buildNode id' t level index le re left right answer p c o)) :
    id' = id ∧ t = family
```

`AspisRRSalt92Clause.lean:19`: model theorem.

```lean
theorem visit_node_consumer {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j : Nat) (id : CommitmentId) (t : Tree) (level index le re : Nat)
    (left right answer : State) (p c : Bool) (o : State × List Bytes)
    (hit : v.call.privateRun.eventAt j = some (.buildNode id t level index le re left right answer p c o)) :
    ∃ (height : Nat) (b : Round50.TreeBuild height) (done : Nat) (root : State),
      b.root = root ∧ valid nodeC v.publicInput v.history v.call.privateRun id t root 0 b ∧
      b.event < done ∧ v.call.privateRun.eventAt done = some (.treeBuilt id t height b.event root) ∧
      NodeReceipt.mk 0 j id t level index left right ∈ b.nodes 0 id t 0
```

The identity theorems establish the generated node identifier and family, including after shifting. The consumer theorem adds validity and the matching completion marker for each observed visit-level node. Its hypotheses select a visit and an event; they do not constrain submissions or queries. These results do not establish the saved-leaf clause or source refinement.

## Ten-item status

1. Partial: visit-level node consumer established; the saved-leaf clause and whole-visit assembly remain.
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

The focused X20 compile and axiom audit are in RR-SALT-ROUND92-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after establishing the visit-level node consumer clause. Next establish the saved-leaf clause and assemble the whole-visit consumer. The nodeC terminal transport and remaining quantitative obligations are open. Status: target not yet established.
