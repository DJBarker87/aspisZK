# RR-SALT round 72: visit-stage coverage, partial

Proved: each stage list at a nodeC campaign visit is independently well formed from the visit's cache, and every event in the visit's installed call belongs to such a stage. Open: validity and received answers in the concatenated run, the nodeC missing-label terminal transport, same-instance inventory and score, the joint terminal satisfier, the terminal mass bound, RR_end_R3, and the size table. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances the model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt72Stages.lean:18`:

```lean
theorem visit_stage_lists {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2)
    (k : Nat) (y : Yc) (es : List SEvent)
    (he : es ∈ stageLists D tape v.history K 18 k y) :
    RoundSalt55.WellFormedTree nodeC v.publicInput v.history ⟨[], es, none⟩
```

This is an independent-stage model result, for any suffix of the stage recursion, starting each stage from the visit cache. It does not establish the consumer on the concatenated run.

`AspisRRSalt72Stages.lean:36`:

```lean
theorem visit_event_stage {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ (run K (genI nodeC D tape C dec)).2.2.2) (e : SEvent)
    (he : e ∈ v.call.privateRun.events) :
    ∃ es ∈ stageLists D tape v.history K 18 (3 * nAttempts D tape v.history) ⟨0, 0, 0, []⟩,
      e ∈ es ∧ RoundSalt55.WellFormedTree nodeC v.publicInput v.history ⟨[], es, none⟩
```

This attaches an independent well-formed stage to every installed visit event. The hypotheses `hv` and `he` are membership in the actual execution and its events; the first theorem's `he` is membership in the generated list. They do not constrain adversary submissions or queries. All other parameters are data. Neither theorem transfers event indices or received answers into the concatenated run.

## Ten-item list

1. Partial: received answers are established for individual stages; concatenated-run attachment remains.
2. Partial: every visit stage is independently valid; concatenated-run validity remains.
3. Partial: each visit event has a well-formed stage witness; whole-run coverage remains.
4. Done for installation at nodeC and exact visit event lists by rounds 66 and 70–71.
5. Done for public campaign replay by round 68; private replay is not claimed.
6. Open: same-instance inventory and visibility, factored saved_exactR3, installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: nodeC missing-label arms, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

The focused X20 compile, source hash, resource measurements, ordered search path and axiom audits are in RR-SALT-ROUND72-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped at independent-stage event attachment, before whole-run consumer validity and nodeC terminal-event transport. Next prove that earlier stage reads preserve oracle agreement while shifting the event indices and received answers into the concatenation, then transport the terminal predicate. Status: target not yet established.
