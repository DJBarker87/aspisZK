# RR-SALT round 79: stage root attachment

Proved: each stage in the nodeC stage list records its computed root in its leaf metadata. Open: the whole-visit consumer, nodeC missing-label terminal transport, joint terminal satisfier, and quantitative END bounds. This is a model theorem, not a source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances the model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorem

`AspisRRSalt79Root.lean:17`:

```lean
theorem stage_list_rooted (D : R3Data) (tape : RTape) (h : History) (K : Bytes → State)
    (x : Public) (height k : Nat) (y : Yc) (es : List SEvent)
    (mem : es ∈ stageLists D tape h K height k y) :
    ∃ (y' : Yc) (c : State) (id : CommitmentId) (root : State),
      es = completed nodeC (famT (stageFamily y')) id
        (stageLeaf D tape h h.replies.length y' c id root K) K height ∧
      value nodeC (stageLeaf D tape h h.replies.length y' c id root K) K height 0 = root
```

The sole propositional hypothesis selects a stage from the constructed list; it does not restrict submissions or queries. The theorem applies at every height, with arbitrary data, tape, history and oracle. It strengthens round 77's stage-list shape with equality of the advertised and computed roots. It does not itself establish the whole-visit consumer or connect the model to the program.

## Ten-item status

1. Partial: visit placement, reverse event coverage and received-answer consistency.
2. Partial: marker coverage and stage-root attachment; whole-visit consumer remains.
3. Partial: stage-level consumer proved; whole-visit coverage remains.
4. Partial: offset-aware online installation and public replay; consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile and axiom audit are recorded in RR-SALT-ROUND79-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after proving stage-root attachment, before whole-visit consumer assembly and nodeC terminal transport. Next use this root equality with reverse marker coverage, then establish saved-leaf and node coverage for the whole visit. Status: target not yet established.
