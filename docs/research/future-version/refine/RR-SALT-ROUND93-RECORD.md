# RR-SALT round 93: saved-leaf marker and coverage

Proved: every saved leaf at an actual nodeC visit has a matching completion marker, and belongs to a marker-selected stage whose leaves have visit receipts. Open: the complete saved-leaf consumer clause, whole-visit consumer, nodeC terminal transport, quantitative terminal arm, terminal satisfier, END endpoint and size table. These are model theorems, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt93Saved.lean:21`: model theorem.

```lean
theorem saved_marker {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ done height event, v.call.privateRun.eventAt done =
      some (.treeBuilt l.instanceId t height event l.root)
```

`AspisRRSalt93Coverage.lean:20`: model theorem.

```lean
theorem saved_selected_coverage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (j done height event : Nat) (pre post : List (List SEvent))
      (y : Yc) (mid : State) (id : CommitmentId) (r : State),
      let leaf := stageLeaf D tape v.history v.history.replies.length y mid id r K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      let b := RoundSalt47.build nodeC leaf K 18 0 (appendShifted [] pre).length
      v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId t height event l.root) ∧
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      (stage.map (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
        some (.treeBuilt l.instanceId t height event l.root) ∧
      (j,l) ∈ b.leaves ∧
      ∀ k q, (k,q) ∈ b.leaves → q.instanceId = id ∧ q.root = r ∧
        ∃ value p c o, v.call.privateRun.eventAt k = some (.commit (famT (stageFamily y)) q value p c o) ∧
          receivedAt nodeC v.publicInput v.history v.call.privateRun k q.address value = q.label
```

The visit premise selects an actual invocation; the saved premise selects an observed commit. Neither restricts adversarial submissions or queries. The first theorem supplies a matching marker; the second selects a stage containing the saved leaf and supplies receipts for every leaf in that selected build. The second does not establish that every same-identifier commit is in that exact build, nor does it establish the full consumer predicate.

## Ten-item status

1. Partial: saved-leaf marker and selected-stage coverage established; the full saved-leaf clause and whole-visit assembly remain.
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

The focused X20 compiles and axiom audits are in RR-SALT-ROUND93-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after connecting the saved leaf to its marker-selected build. Next identify all same-identifier commits with that exact build, assemble the whole-visit consumer, then transport the terminal event to nodeC. Status: target not yet established.
