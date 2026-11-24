# RR-SALT round 98: bounded saved leaves and visit stages

Proved: a saved leaf at an installed nodeC visit has a leaf index below 2^18 in an actual completed stage; every visit stage has a counter below both its attempt census and 24. These are separate witnesses; their identification, the derivation-address inventory, visibility, stored-arm routing, joint satisfier, terminal mass bounds, END endpoint and size table remain open. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt98Bound.lean:16`, model helper:

```lean
theorem build_leaf_bounded (node : NodeAddress) (leaf : Nat → Leaf) (K : Bytes → State)
    (height start off j : Nat) (l : Leaf)
    (mem : (j,l) ∈ (RoundSalt47.build node leaf K height start off).leaves) :
    ∃ i, l = leaf i ∧ start * 2^height ≤ i ∧ i < (start + 1) * 2^height
```

The membership hypothesis selects a build leaf. The theorem bounds its input index; it does not assert every index occurs.

`AspisRRSalt98Bound.lean:34`, model theorem:

```lean
theorem saved_stage_bounded {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State)
      (id : CommitmentId) (r : State) (i : Nat),
      RoundSalt82.visitStages D tape K v = pre ++
        completed nodeC (famT (stageFamily y)) id
          (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 :: post ∧
      l = stageLeaf D tape v.history v.history.replies.length y mid id r K i ∧ i < 2^18
```

The hypotheses select an actual visit and save; they do not constrain adversarial submissions or queries. This gives no derivation-address read or bound on the particular stage state `y`.

`AspisRRSalt98Stage.lean:16`, model theorem:

```lean
theorem visit_stage_bounded (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) (es : List SEvent)
    (mem : es ∈ RoundSalt82.visitStages D tape K v) :
    ∃ (y : Yc) (mid root : State),
      es = completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D tape v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root K) K 18 ∧
      y.s < 3 * nAttempts D tape v.history ∧ y.s < 24
```

The hypothesis selects a stage from the visit's deterministic stage list. It imposes no restriction on adversarial submissions or queries. This bound has not yet been attached to the leaf witness in `saved_stage_bounded`. There are no cryptographic assumptions or external contracts.

## Ten-item status

1–3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed events, public replay and visit consumer established; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: exact pre-sampling, saved-label consistency, bounded saved leaf index and separately bounded visit stage established; same-witness attachment, derivation-address inventory, visibility and installed-table score remain.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion established; stored-arm routing and mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND98-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after the two separate bounds in item 6. Next identify the bounded stage witness with the saved leaf's stage, prove the actual derivation read and inventory on the pre-sampled run, attach visibility and route the stored arm, then construct the joint satisfier. No terminal mass bound or numerical table is claimed. Status: target not yet established.
