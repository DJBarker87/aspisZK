# RR-SALT round 88: occurrence offsets and forward leaf coverage

Proved: a commit and same-identifier marker at an actual nodeC visit share one stage occurrence and absolute offset; that stage's indexed build contains the commit at its absolute index. Open: reverse leaf coverage, whole-visit consumer, nodeC terminal-event transport and quantitative terminal arm, terminal satisfier, END endpoint and size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt88Occurrence.lean:16`: Composition of offset-aware stage traversal.

```lean
theorem appendShifted_append (es : List SEvent) (a b : List (List SEvent)) :
    appendShifted es (a ++ b) = appendShifted (appendShifted es a) b
```

`AspisRRSalt88Occurrence.lean:23`: An observed indexed event has a stage occurrence with its actual preceding stages and bounds.

```lean
theorem indexed_occurrence (es : List SEvent) (stages : List (List SEvent))
    (i : Nat) (e : SEvent) (lower : es.length ≤ i)
    (hit : (appendShifted es stages)[i]? = some e) :
    ∃ pre stage post, stages = pre ++ stage :: post ∧
      let before := appendShifted es pre
      before.length ≤ i ∧ i < before.length + stage.length ∧
      (stage.map (shiftEvent before.length))[i - before.length]? = some e
```

`AspisRRSalt88Offset.lean:17`: A list decomposition identifies the entry at the prefix length.

```lean
theorem lookup_decomposition {α : Type} (xs pre post : List α) (x : α)
    (eq : xs = pre ++ x :: post) : xs[pre.length]? = some x
```

`AspisRRSalt88Offset.lean:25`: At an actual visit, a commit and same-identifier marker select the same stage occurrence and absolute offset.

```lean
theorem visit_commit_marker_offset {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ pre stage post,
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      let before := appendShifted [] pre
      before.length ≤ j ∧ before.length ≤ done ∧
      (stage.map (shiftEvent before.length))[j - before.length]? = some (.commit t l value p c o) ∧
      (stage.map (shiftEvent before.length))[done - before.length]? =
        some (.treeBuilt l.instanceId family height rootEvent root)
```

`AspisRRSalt88Leaf.lean:17`: A commit in a shifted completed stage is a leaf of its absolute-index build.

```lean
theorem shifted_commit_in_build (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off j : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[j]? =
      some (.commit t l v p c o)) :
    (off+j,l) ∈ (RoundSalt47.build node leaf K height 0 off).leaves
```

`AspisRRSalt88Leaf.lean:36`: At an actual visit, a same-identifier marker selects a stage whose absolute-index build contains the commit.

```lean
theorem visit_commit_in_marker_build {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (r : State),
      let stage := completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      (stage.map (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
        some (.treeBuilt l.instanceId family height rootEvent root) ∧
      (j,l) ∈ (RoundSalt47.build nodeC
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0
          (appendShifted [] pre).length).leaves
```

The occurrence and event hypotheses select actual observed visits, events, list positions, or list decompositions. They do not constrain adversarial submissions or queries. Other parameters are arbitrary. The selected marker is retained in the same shifted stage in the final theorem; the theorem proves only the forward leaf direction. No new cryptographic or trust hypotheses were introduced.

## Ten-item status

1. Partial: same-offset stage occurrence and forward leaf coverage; reverse coverage remains.
2. Partial: marker ordering established earlier; whole-visit coverage remains.
3. Partial: stage consumer established earlier; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay established earlier; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND88-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after forward leaf coverage, before its reverse direction and the whole-visit consumer. Next prove that every leaf of the selected absolute-index build has its corresponding visit commit with the same identifier, then assemble the consumer and transport the missing-label terminal event to nodeC. The requested terminal arm, quantitative bound and size table remain undelivered. Status: target not yet established.
