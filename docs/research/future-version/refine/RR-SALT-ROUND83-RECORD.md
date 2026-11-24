# RR-SALT round 83: indexed visit markers

Proved: an indexed event outside a prefix belongs to a specific stage occurrence, and every marker at its actual nodeC visit index identifies its stage and occurs after its root event. Open: same-instance cross-stage leaf coverage, whole-visit consumer, nodeC terminal transport and mass, the joint terminal satisfier, END endpoint, and size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt83Index.lean:17`:

```lean
theorem indexed_stage (es : List SEvent) (stages : List (List SEvent))
    (i : Nat) (e : SEvent) (lower : es.length ≤ i)
    (hit : (appendShifted es stages)[i]? = some e) :
    ∃ stage ∈ stages, ∃ before after,
      appendShifted es stages = before ++ stage.map (shiftEvent before.length) ++ after ∧
      before.length ≤ i ∧ i < before.length + stage.length ∧
      (stage.map (shiftEvent before.length))[i - before.length]? = some e
```

`AspisRRSalt83Marker.lean:17`:

```lean
theorem shifted_marker_at (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height off pos : Nat)
    (id' : CommitmentId) (family' : Tree) (height' rootEvent : Nat) (root : State)
    (hit : ((completed node family id leaf K height).map (shiftEvent off))[pos]? =
      some (.treeBuilt id' family' height' rootEvent root)) :
    pos = cellCount height ∧ id' = id ∧ family' = family ∧ height' = height ∧
      rootEvent = off + (cellCount height - 1) ∧ root = value node leaf K height 0
```

`AspisRRSalt83Marker.lean:44`:

```lean
theorem visit_marker_index {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (done : Nat) (id : CommitmentId) (t : Tree) (height rootEvent : Nat) (root : State)
    (hit : v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)) :
    ∃ (y : Yc) (c : State) (id' : CommitmentId) (root' : State) (before after : List SEvent),
      let leaf := stageLeaf D tape v.history v.history.replies.length y c id' root' K
      let stage := completed nodeC (famT (stageFamily y)) id' leaf K 18
      stage ∈ RoundSalt82.visitStages D tape K v ∧
      v.call.privateRun.events = before ++ stage.map (shiftEvent before.length) ++ after ∧
      done = before.length + cellCount 18 ∧ id = id' ∧ t = famT (stageFamily y) ∧
      height = 18 ∧ rootEvent = before.length + (cellCount 18 - 1) ∧
      root = value nodeC leaf K 18 0
```

`AspisRRSalt83Marker.lean:72`:

```lean
theorem visit_marker_ordered {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (done : Nat) (id : CommitmentId) (t : Tree) (height rootEvent : Nat) (root : State)
    (hit : v.call.privateRun.eventAt done = some (.treeBuilt id t height rootEvent root)) :
    rootEvent < done
```

The prefix inequality in `indexed_stage` selects an event after the initial constructed prefix; the indexed lookup identifies its actual occurrence. `shifted_marker_at` assumes only a lookup of the selected marker in a completed stage. `visit_marker_index` and `visit_marker_ordered` assume membership in the constructed campaign visits and an indexed lookup of the observed marker. These hypotheses select observed data and do not restrict adversarial submissions or queries. All other arguments are arbitrary. The results identify and order the marker, but do not establish cross-stage leaf coverage, a whole consumer, a probability bound, or a source-to-model refinement.

## Ten-item status

1. Partial: named visit and stage-list interface and actual-index marker identification.
2. Partial: actual marker ordering; same-instance cross-stage leaf coverage remains.
3. Partial: stage consumer and rooted witnesses; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compiles and axiom audits are in RR-SALT-ROUND83-RECEIPTS.json; dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after identifying the stage containing an arbitrary marker at its actual index and proving its ordering. Next prove same-instance cross-stage leaf coverage and assemble the whole-visit consumer; then transport the missing-label terminal event to the parameterised verifier. The terminal arm and size table remain undelivered. Status: target not yet established.
