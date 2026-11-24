# RR-SALT round 85: stage occurrence uniqueness

Proved: the deterministic nodeC stage traversal indexes the actual stage list, and two occurrences with the same stage identifier or completion-marker identifier have the same position. Open: same-instance cross-stage leaf coverage, the whole-visit consumer, the nodeC missing-label terminal transport and its mass, the joint terminal satisfier, the END endpoint and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt85Occurrence.lean:35`:

```lean
theorem stageLists_lookup (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height i k : Nat) (y : Yc) (hi : i < k) :
    (stageLists D tape h K height k y)[i]? =
      some (stageEntry D tape h K height (stageState D tape h K height i y))
```

`AspisRRSalt85Occurrence.lean:51`:

```lean
theorem stageState_counter (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height i : Nat) (y : Yc) :
    (stageState D tape h K height i y).s = y.s + i
```

`AspisRRSalt85Occurrence.lean:58`:

```lean
theorem stageState_id_unique (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height i j : Nat) (y : Yc)
    (same : stageId h.replies.length (stageState D tape h K height i y) =
      stageId h.replies.length (stageState D tape h K height j y)) : i = j
```

`AspisRRSalt85Occurrence.lean:67`:

```lean
theorem stageEntry_marker_id (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height : Nat) (y : Yc)
    (id : CommitmentId) (t : Tree) (n rootEvent : Nat) (root : State)
    (hit : SEvent.treeBuilt id t n rootEvent root ∈ stageEntry D tape h K height y) :
    id = stageId h.replies.length y
```

`AspisRRSalt85Occurrence.lean:78`:

```lean
theorem stageLists_marker_unique (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height i j : Nat) (y : Yc) (id : CommitmentId)
    (t1 t2 : Tree) (n1 n2 e1 e2 : Nat) (r1 r2 : State)
    (h1 : SEvent.treeBuilt id t1 n1 e1 r1 ∈
      stageEntry D tape h K height (stageState D tape h K height i y))
    (h2 : SEvent.treeBuilt id t2 n2 e2 r2 ∈
      stageEntry D tape h K height (stageState D tape h K height j y)) : i = j
```

`AspisRRSalt85Occurrence.lean:90`:

```lean
theorem stageLists_occurrence_unique (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height i j k : Nat) (y : Yc) (hi : i < k)
    (same : stageId h.replies.length (stageState D tape h K height i y) =
      stageId h.replies.length (stageState D tape h K height j y)) :
    i = j ∧ ∃ stage, (stageLists D tape h K height k y)[i]? = some stage ∧
      (stageLists D tape h K height k y)[j]? = some stage
```

The lookup bound selects an existing stage occurrence. Equality of identifiers and marker membership identify observed occurrences; they do not constrain adversarial submissions or queries. Other arguments are arbitrary. The results do not establish that a commit with the same identifier belongs to the selected stage, nor a whole-visit consumer or probability estimate.

## Ten-item status

1. Partial: stage occurrences are uniquely identified; same-instance cross-stage leaf coverage remains.
2. Partial: actual marker ordering exists from earlier rounds; whole-visit coverage remains.
3. Partial: stage consumer and rooted witnesses exist from earlier rounds; whole-visit assembly remains.
4. Partial: offset-aware installation and public replay exist; whole-visit consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND85-RECEIPTS.json; dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after identifying the unique stage occurrence from its marker identifier. Next connect arbitrary commit events to their stage identifiers and use occurrence uniqueness to prove same-instance leaf coverage, then assemble the whole-visit consumer and transport the terminal event. The terminal arm, its quantitative bound, and size table remain undelivered. Status: target not yet established.
