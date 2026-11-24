# RR-SALT round 74: offset-aware installed events

Proved: the instrumented call shifts each stage's child references and completion marker by the length of the preceding event list; the call and campaign preserve public reads and outcome, including at the nodeC terminal. At every nodeC visit the installed events are identified with the shifted stage lists. A shifted embedded stage is valid at absolute indices under explicit metadata, received-answer, and run-shape hypotheses. Shifting preserves recorded reads and visit caches agree with the oracle. Open: discharging the embedded-stage hypotheses for every actual visit, assembling the whole-run consumer, terminal-event transport and its mass, same-instance inventory and score, the joint satisfier, RR_end_R3 and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorems

All declarations below are model theorems. The typed arguments identify arbitrary data and execution parameters. No assumption constrains adversary submissions or queries. The visit-membership hypothesis selects a visit of the actual campaign. The metadata, received-answer and shape hypotheses in `embedded_shifted_valid` state the stage's leaf metadata, oracle consistency and its exact placement in a run; they have not yet been discharged for all visits.

`AspisRRSalt74Offset.lean:33`:

```lean
theorem instrumented_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    let a := eval K (instrumented node D tape x h height k y es)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.1 = b.2
```

The offset-aware chain has the same reads and call result as the plain chain.

`AspisRRSalt74Offset.lean:60`:

```lean
theorem installedCall_replay (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    let a := eval K (installedCall node D tape x h height k y)
    let b := eval K (plain node D tape x h height k y)
    a.1 = b.1 ∧ a.2.toCallRecord = b.2.toCallRecord
```

Installing its events preserves the reads and public call record.

`AspisRRSalt74Identification.lean:20`:

```lean
theorem instrumented_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    (eval K (instrumented nodeC D tape x h height k y es)).2.2 =
      appendShifted es (stageLists D tape h K height k y)
```

The chain records precisely the sequentially shifted stage lists.

`AspisRRSalt74Identification.lean:32`:

```lean
theorem installed_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) :
    (eval K (installedCall nodeC D tape x h height k y)).2.privateRun.events =
      appendShifted [] (stageLists D tape h K height k y)
```

The installed call records exactly those shifted stage lists.

`AspisRRSalt74Campaign.lean:29`:

```lean
theorem call_reply (node : NodeAddress) (D : R3Data) (tape : RTape)
    (x : Public) (h : History) (K : Bytes → State) (height k : Nat) (y : Yc) :
    eval K (RoundSalt67.replyOnly (installedCall node D tape x h height k y)) =
    eval K (RoundSalt67.replyOnly (plain node D tape x h height k y))
```

The offset-aware call preserves the public reply and reads.

`AspisRRSalt74Campaign.lean:37`:

```lean
theorem campaign_call (node : NodeAddress) (D : R3Data) (tape : RTape)
    (s : Fin 1) (x : Public) (h : History) (K : Bytes → State) :
    eval K (RoundSalt67.replyOnly (callCode node D tape s x h)) =
      eval K (RoundSalt67.replyOnly (RoundSalt61.callCode node D tape s x h))
```

This is the call-level replay at the campaign height and stage count.

`AspisRRSalt74Campaign.lean:45`:

```lean
theorem campaign_game (node : NodeAddress) (D : R3Data) (tape : RTape)
    (K : Bytes → State) (adv : Adversary) (j : Nat) (xs hs : List Public)
    (q : Nat) (h : History) :
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (callCode node D tape)
      Round155.tape Round155.tape adv j xs hs q h)) =
    eval K (erase (VisitTrace.game (sampleR D.P D.acc tape) (RoundSalt61.callCode node D tape)
      Round155.tape Round155.tape adv j xs hs q h))
```

The adaptive games have identical erased evaluations.

`AspisRRSalt74Campaign.lean:59`:

```lean
theorem campaign_replay {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    ((run K (genI node D tape C dec)).1, (run K (genI node D tape C dec)).2.1) =
    ((run K (genPlain node D tape C dec)).1, (run K (genPlain node D tape C dec)).2.1)
```

The terminal campaign has the same public outcome and ordered reads as its uninstrumented counterpart.

`AspisRRSalt74Campaign.lean:67`:

```lean
theorem visit_events {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) :
    v.call.privateRun.events = appendShifted []
      (stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩)
```

Every nodeC visit records the shifted stage lists.

`AspisRRSalt74Shift.lean:15`:

```lean
theorem events_shift (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n i off base : Nat) :
    (events node family id leaf K n i off).map (shiftEvent base) =
      events node family id leaf K n i (base + off)
```

Shifting a stage is the same as constructing its indexed events at the shifted base.

`AspisRRSalt74Shift.lean:27`:

```lean
theorem completed_shift (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (leaf : Nat → Leaf) (K : Bytes → State) (n base : Nat) :
    (completed node family id leaf K n).map (shiftEvent base) =
      events node family id leaf K n 0 base ++
      [.treeBuilt id family n (base + (cellCount n - 1)) (value node leaf K n 0)]
```

The same identity holds for the completed stage and its marker.

`AspisRRSalt74Shift.lean:36`:

```lean
theorem embedded_shifted_valid (node : NodeAddress) (family : Tree) (id : CommitmentId)
    (root : State) (leaf : Nat → Leaf) (K : Bytes → State) (x : Public)
    (h : History) (r : SRun)
    (metadata : ∀ i, (leaf i).instanceId = id ∧ (leaf i).root = root ∧
      (leaf i).position = i ∧ (leaf i).label = K (leaf i).address)
    (recvd : ∀ j a, receivedAt node x h r j a (K a) = K a)
    (n : Nat) (before after : List SEvent)
    (shape : r.events = before ++ (completed node family id leaf K n).map
      (shiftEvent before.length) ++ after) :
    valid node x h r id family root 0 (RoundSalt47.build node leaf K n 0 before.length)
```

A shifted stage embedded in a run has a valid absolute-index tree, under the stated structural and oracle hypotheses.

`AspisRRSalt74Received.lean:16`:

```lean
theorem shift_reads (node : NodeAddress) (x : Public) (base : Nat) (e : SEvent) :
    eventReads node x (shiftEvent base e) = eventReads node x e
```

Shifting an event preserves its structured reads.

`AspisRRSalt74Received.lean:20`:

```lean
theorem appendShifted_reads (node : NodeAddress) (x : Public)
    (es : List SEvent) (stages : List (List SEvent)) :
    (appendShifted es stages).flatMap (eventReads node x) =
      es.flatMap (eventReads node x) ++ stages.flatten.flatMap (eventReads node x)
```

Accumulating shifted stages preserves the flattened read sequence.

`AspisRRSalt74Received.lean:30`:

```lean
theorem visit_agree {n : Nat} (node : NodeAddress) (D : R3Data) (tape : RTape)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (v : Invocation SRun) (hv : v ∈ (run K (genI node D tape C dec)).2.2.2) :
    TableAgrees K v.history.table
```

The history table agrees with the oracle at each visit of the corrected campaign.

## Ten-item status

1. Partial: corrected shifts preserve all structured reads and the corrected visit's initial cache agrees. Received-answer consistency at those visits remains to be attached.
2. Partial: shifted embedded stages have absolute-index validity under the stated hypotheses; actual visit attachment and every marker remain.
3. Partial: whole-run consumer and coverage remain.
4. Partial: the corrected online installed campaign is defined; nodeC visit events are identified with shifted stages. Full consumer attachment remains.
5. Done at public replay level: corrected campaign has the same reads and public outcome as the uninstrumented parameterised campaign.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both arms' mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The axiom audit for `shift_reads` is `[propext]`; for `events_shift`, `completed_shift` and `appendShifted_reads` it is `[propext, Quot.sound]`; every other theorem above has `[propext, Classical.choice, Quot.sound]`. Focused X20 compile receipts are in RR-SALT-ROUND74-RECEIPTS.json; the committed path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped after conditional embedded-stage validity and corrected campaign identification, before establishing all-visit received answers and the whole-run consumer. Next prove those attachments, then transport the missing-label arms to nodeC. Status: target not yet established.
