# RR-SALT round 86: commit and stage identity

Proved: a generated commit identifies its stage, and a commit and completion marker with the same identifier occur in the same stage entry. Open: lifting this identity to shifted visit indices, cross-stage leaf coverage, the whole-visit consumer, the nodeC terminal transport and its mass, the joint terminal satisfier, the END endpoint, and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt86Commit.lean:16`:

```lean
theorem events_commit_leaf (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (height i off : Nat)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ events node family id leaf K height i off) :
    ∃ j, l = leaf j
```

`AspisRRSalt86Commit.lean:33`:

```lean
theorem stageEntry_commit_id (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height : Nat) (y : Yc)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (hit : SEvent.commit t l v p c o ∈ stageEntry D tape h K height y) :
    l.instanceId = stageId h.replies.length y
```

`AspisRRSalt86Commit.lean:46`:

```lean
theorem commit_marker_stage_unique (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height i j : Nat) (y : Yc)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (family : Tree) (n rootEvent : Nat) (root : State)
    (hc : SEvent.commit t l v p c o ∈
      stageEntry D tape h K height (stageState D tape h K height i y))
    (hm : SEvent.treeBuilt l.instanceId family n rootEvent root ∈
      stageEntry D tape h K height (stageState D tape h K height j y)) : i = j
```

`AspisRRSalt86Coverage.lean:15`:

```lean
theorem stageLists_length (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) : (stageLists D tape h K height k y).length = k
```

`AspisRRSalt86Coverage.lean:21`:

```lean
theorem stage_member_index (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (stage : List SEvent)
    (mem : stage ∈ stageLists D tape h K height k y) :
    ∃ i, i < k ∧ stage = stageEntry D tape h K height (stageState D tape h K height i y)
```

`AspisRRSalt86Coverage.lean:37`:

```lean
theorem same_id_stage (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (height k : Nat) (y : Yc) (a b : List SEvent)
    (ha : a ∈ stageLists D tape h K height k y)
    (hb : b ∈ stageLists D tape h K height k y)
    (t : Tree) (l : Leaf) (v : State) (p c : Bool) (o : State × List Bytes)
    (family : Tree) (n rootEvent : Nat) (root : State)
    (hc : SEvent.commit t l v p c o ∈ a)
    (hm : SEvent.treeBuilt l.instanceId family n rootEvent root ∈ b) : a = b
```

The membership and equality hypotheses select observed events or entries; they do not constrain adversarial submissions or queries. All other parameters are arbitrary. `events_commit_leaf` identifies a supplied leaf in a generated subtree; `stageEntry_commit_id` identifies its stage. `commit_marker_stage_unique` identifies traversal positions; `stageLists_length` and `stage_member_index` relate entries to those positions; `same_id_stage` identifies the two entries. These statements do not yet establish indexed leaf coverage or the consumer.

## Ten-item status

1. Partial: commit and marker stage identity; shifted visit coverage remains.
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

Focused X20 compiles and axiom audits are in RR-SALT-ROUND86-RECEIPTS.json. Dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at same-stage identity for unshifted stage entries. Next lift it to actual shifted visit indices and combine it with stage leaf coverage to assemble the whole-visit consumer. The nodeC terminal arm, quantitative bound, and size table remain undelivered. Status: target not yet established.
