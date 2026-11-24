# RR-SALT round 75: received answers in the offset-aware campaign

Proved: every structured read in the offset-shifted stage lists records the complete-oracle answer; every received answer, including a cached answer, agrees with the complete oracle at every visit of the corrected nodeC campaign. Open: absolute-index validity and marker coverage for actual concatenated visits, the nodeC missing-label terminal transport, the joint satisfier, the mass bounds, RR_end_R3 and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Theorems

`AspisRRSalt75Received.lean:16`:

```lean
theorem shifted_consistent (D : R3Data) (tape : RTape) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (x : Public) :
    ∀ av ∈ (appendShifted [] (stageLists D tape h K height k y)).flatMap
      (eventReads nodeC x), av.2 = K av.1
```

This transfers consistency to offset-shifted stage lists for arbitrary height and stage count. It does not establish consumer validity.

`AspisRRSalt75Visit.lean:16`:

```lean
theorem visit_received {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (j : Nat) (a : Bytes) :
    receivedAt nodeC v.publicInput v.history v.call.privateRun j a (K a) = K a
```

The sole propositional hypothesis selects a visit in the actual run; it imposes no restriction on adversary submissions or queries. The result covers cached and fallback answers. It does not prove whole-run consumer validity or terminal transport.

## Ten-item status

1. Done for received-answer consistency at corrected nodeC campaign visits.
2. Partial: round 74's absolute-index validity still requires actual stage placement and metadata at visits.
3. Partial: whole-run marker coverage and consumer assembly remain.
4. Partial: offset-aware online installation and shifted visit identification were established in round 74; consumer attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label terminal transport and both arms' mass bounds.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Both theorems have axiom audit `[propext, Classical.choice, Quot.sound]`. Focused X20 compile receipts are in RR-SALT-ROUND75-RECEIPTS.json; the committed path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped after attaching received-answer consistency, before actual-visit absolute-index stage validity. Next prove stage placement and metadata for every shifted stage, then marker coverage and the nodeC terminal-event transport. Status: target not yet established.
