# RR-SALT round 89: selected occurrence leaf coverage

Proved: the selected nodeC stage is valid at the exact occurrence offset and every indexed leaf in its build has a visit receipt; the marker-selected build combines this reverse coverage with round 88's forward coverage. Open: the whole-visit consumer, nodeC terminal-event transport and quantitative terminal arm, terminal satisfier, END endpoint and size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt89Coverage.lean:20`: model theorem.

```lean
theorem occurrence_valid {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (root : State)
    (shape : RoundSalt82.visitStages D tape K v = pre ++
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18 :: post) :
    valid nodeC v.publicInput v.history v.call.privateRun id (famT (stageFamily y)) root 0
      (RoundSalt47.build nodeC (stageLeaf D tape v.history v.history.replies.length y mid id root K)
        K 18 0 (appendShifted [] pre).length)
```

`AspisRRSalt89Coverage.lean:49`: model theorem.

```lean
theorem occurrence_leaf_receipt {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (root : State)
    (shape : RoundSalt82.visitStages D tape K v = pre ++
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18 :: post)
    (j : Nat) (l : Leaf)
    (member : (j,l) ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape v.history v.history.replies.length y mid id root K) K 18 0
      (appendShifted [] pre).length).leaves) :
    l.instanceId = id ∧ l.root = root ∧
      ∃ value p c o, v.call.privateRun.eventAt j = some (.commit (famT (stageFamily y)) l value p c o) ∧
        receivedAt nodeC v.publicInput v.history v.call.privateRun j l.address value = l.label
```

`AspisRRSalt89Selected.lean:18`: model theorem.

```lean
theorem selected_build_leaf_coverage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (j done : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool)
    (o : State × List Bytes) (family : Tree) (height rootEvent : Nat) (root : State)
    (hc : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt l.instanceId family height rootEvent root)) :
    ∃ (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (r : State),
      let leaf := stageLeaf D tape v.history v.history.replies.length y mid id r K
      let stage := completed nodeC (famT (stageFamily y)) id leaf K 18
      let b := RoundSalt47.build nodeC leaf K 18 0 (appendShifted [] pre).length
      RoundSalt82.visitStages D tape K v = pre ++ stage :: post ∧
      (stage.map (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
        some (.treeBuilt l.instanceId family height rootEvent root) ∧
      (j,l) ∈ b.leaves ∧
      ∀ k q, (k,q) ∈ b.leaves → q.instanceId = id ∧ q.root = r ∧
        ∃ value p c o, v.call.privateRun.eventAt k = some (.commit (famT (stageFamily y)) q value p c o) ∧
          receivedAt nodeC v.publicInput v.history v.call.privateRun k q.address value = q.label
```

The visit membership identifies an actual instrumented invocation. The stage decomposition identifies an occurrence in its list; the leaf membership selects an entry of that occurrence's build. The commit and marker hypotheses in the selected-build theorem are observed events, not restrictions on adversarial submissions or queries. All other parameters are arbitrary. No new cryptographic or trust hypotheses were introduced. The results do not establish the whole-visit consumer or a source refinement.

## Ten-item status

1. Partial: same-offset occurrence and forward and reverse leaf coverage for the marker-selected build; whole-visit assembly remains.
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

Focused X20 compiles and axiom audits are in RR-SALT-ROUND89-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after selected-occurrence reverse coverage, before the whole-visit consumer. Next assemble that consumer using the selected build and the existing node and marker coverage, then transport the missing-label terminal event to nodeC. The terminal arm, quantitative bound and size table remain undelivered. Status: target not yet established.
