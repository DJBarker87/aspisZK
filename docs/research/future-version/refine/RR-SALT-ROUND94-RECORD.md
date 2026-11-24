# RR-SALT round 94: whole-visit consumer and terminal replay

Proved: all same-identifier commits lie in the marker-selected build, and the complete parameterised tree consumer holds at every installed nodeC campaign visit. Defined the two-arm node-address-parameterised missing-label event, proved its old-address equivalence and terminal acceptance replay. Open: nodeC accepted-path and hidden-window transport, terminal mass bound, joint terminal satisfier, END endpoint, and size table. These are model results, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt94Coverage.lean:20`: model theorem.

```lean
theorem marker_prefix_unique (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) (pre post pre' post' : List (List SEvent))
    (a b : List SEvent) (id : CommitmentId) (t t' : Tree)
    (height height' event event' : Nat) (root root' : State)
    (ea : RoundSalt82.visitStages D tape K v = pre ++ a :: post)
    (eb : RoundSalt82.visitStages D tape K v = pre' ++ b :: post')
    (ha : SEvent.treeBuilt id t height event root ∈ a)
    (hb : SEvent.treeBuilt id t' height' event' root' ∈ b) : pre = pre' ∧ a = b
```

`AspisRRSalt94Coverage.lean:53`: model theorem.

```lean
theorem selected_all_commits {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K)
    (pre post : List (List SEvent)) (y : Yc) (mid : State) (id : CommitmentId) (r : State)
    (done : Nat) (family : Tree) (height event : Nat) (root : State)
    (shape : RoundSalt82.visitStages D tape K v = pre ++
      completed nodeC (famT (stageFamily y)) id
        (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 :: post)
    (marker : ((completed nodeC (famT (stageFamily y)) id
      (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18).map
        (shiftEvent (appendShifted [] pre).length))[done - (appendShifted [] pre).length]? =
      some (.treeBuilt id family height event root))
    (j : Nat) (t : Tree) (l : Leaf) (value : State) (p c : Bool) (o : State × List Bytes)
    (same : l.instanceId = id)
    (hit : v.call.privateRun.eventAt j = some (.commit t l value p c o))
    (hm : v.call.privateRun.eventAt done = some (.treeBuilt id family height event root)) :
    (j,l) ∈ (RoundSalt47.build nodeC
      (stageLeaf D tape v.history v.history.replies.length y mid id r K) K 18 0
      (appendShifted [] pre).length).leaves
```

`AspisRRSalt94Consumer.lean:19`: model theorem.

```lean
theorem visit_wellFormedTree {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun
```

`AspisRRSalt94Terminal.lean:31`: model theorem.

```lean
theorem missingLabel_old (D : LiteralByteProtocol.Decoder) (z : Round56.Observation) :
    missingLabel (nodeAddrT 0x12) D z ↔ Round64.MissingLabelSHA2 D z
```

`AspisRRSalt94Terminal.lean:37`: model theorem.

```lean
theorem terminal_accept (node : NodeAddress) (H : Bytes → State) (G : Trace SRun Outcome)
    (D : LiteralByteProtocol.Decoder)
    (accepted : (eval H (VisitTrace.erase (VisitTrace.experiment D (RoundSalt68.terminal node) G))).2.2 = true) :
    let z := VisitTrace.run H (VisitTrace.experiment D (RoundSalt68.terminal node) G)
    z.2.1.2 = true ∧ (terminalReplay node D z).2.2 = true
```

The visit and event hypotheses select observed data, and the same-identifier hypothesis identifies the requested commit; none constrains adversary submissions or queries. The acceptance hypothesis in `terminal_accept` selects an accepted execution. The prefix lemma's hypotheses select marker occurrences. No new cryptographic or external contract is assumed.

`marker_prefix_unique` identifies a single occurrence; `selected_all_commits` supplies the forward coverage. `visit_wellFormedTree` includes the reverse coverage, node and marker clauses. It does not connect to emitted code. `missingLabel_old` establishes both event arms at the old address; `terminal_accept` establishes replay acceptance for any address function, including nodeC. Neither establishes a nodeC accepted-path theorem or a probability bound.

## Ten-item status

1. Done at the model whole-visit consumer level.
2. Done at the model whole-visit marker level.
3. Done at the model whole-visit consumer level.
4. Partial: installed nodeC events, public replay and visit consumer are established; downstream terminal attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Partial: parameterised two-arm event and terminal acceptance replay; accepted-path window transport and both mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND94-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at the nodeC accepted-path and hidden-window transport. Next prove the parameterised tree grammar and accepted-path read theorem at nodeC, attach the terminal window and inventories, and establish the mass bounds and joint satisfier. Status: target not yet established.
