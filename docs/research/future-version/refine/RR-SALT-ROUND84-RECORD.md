# RR-SALT round 84: stage identifiers and stage intervals

Proved: within a call, equality of stage identifiers implies equality of the stage counters; every entry in the constructed stage list carries the identifier of a counter in the list's traversal interval. Open: uniqueness of the stage occurrence with a given counter, same-instance cross-stage leaf coverage, whole-visit consumer, nodeC terminal transport and its mass, the joint terminal satisfier, END endpoint and size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt84StageId.lean:10`:

```lean
theorem stageId_counter_injective (m : Nat) (y z : Yc)
    (same : stageId m y = stageId m z) : y.s = z.s
```

The equality selects two stages with the same identifier in a fixed call; it is not a restriction on adversarial submissions or queries. This establishes counter equality, not equality of the rest of the stage state or stage list entries.

`AspisRRSalt84Stages.lean:17`:

```lean
theorem stage_list_indexed (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (es : List SEvent)
    (mem : es ∈ stageLists D tape h K height k y) :
    ∃ (z : Yc) (c root : State),
      es = completed nodeC (famT (stageFamily z)) (stageId h.replies.length z)
        (stageLeaf D tape h h.replies.length z c (stageId h.replies.length z) root K) K height ∧
      y.s ≤ z.s ∧ z.s < y.s + k
```

The membership hypothesis selects an existing stage entry. All remaining arguments are arbitrary; it does not restrict adversarial submissions or queries. The interval characterizes a witness for each entry, but does not prove uniqueness of occurrences or cross-stage coverage.

## Ten-item status

1. Partial: indexed stage interval and identifier injectivity; same-instance cross-stage leaf coverage remains.
2. Partial: actual marker ordering; whole-visit coverage remains.
3. Partial: stage consumer and rooted witnesses; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND84-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped before proving uniqueness of the occurrence for each stage counter. Next establish that uniqueness, combine it with the identifier result to obtain cross-stage leaf coverage, assemble the whole-visit consumer, and transport the terminal event to nodeC. The terminal arm, its quantitative bound, and size table remain undelivered. Status: target not yet established.
