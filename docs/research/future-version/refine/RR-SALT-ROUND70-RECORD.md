# RR-SALT round 70: nodeC call event identification, partial

Proved: the complete-oracle execution of the nodeC instrumented call accumulates exactly the completed indexed stage lists, including markers, and installation preserves that exact list. Open: the attachment of this equality to every campaign visit, the nodeC missing-label terminal transport, the same-instance inventory and score, the joint terminal satisfier, the terminal mass bound, RR_end_R3 and the size table. These are model results, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances model transport for RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt70Chain.lean:17` defines `stageLists` recursively along the actual complete-oracle `midC` and tree evaluations. Each element is the completed nodeC indexed stage, including its marker, with the computed root. It is a model computation, not a claim about the real program.

`AspisRRSalt70Chain.lean:28`:

```lean
theorem instrumented_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) (es : List SEvent) :
    (eval K (instrumented nodeC D tape x h height k y es)).2.2 =
      es ++ (stageLists D tape h K height k y).flatten
```

`AspisRRSalt70Install.lean:15`:

```lean
theorem installed_events (D : R3Data) (tape : RTape) (x : Public) (h : History)
    (K : Bytes → State) (height k : Nat) (y : Yc) :
    (eval K (installedCall nodeC D tape x h height k y)).2.privateRun.events =
      (stageLists D tape h K height k y).flatten
```

Both are model theorems with no propositional hypotheses and no restrictions on submissions or queries. The first lifts round 69's single-stage equality through the call chain; the second lifts it through installation. Neither states that a particular installed call is a campaign visit, nor proves that the concatenated run satisfies the whole-run consumer.

## Ten-item list

1. Partial: the stage lists installed by a call are identified; campaign visit attachment remains.
2. Partial: all-height constructed stage validity exists; lift it to actual visits and the concatenated run.
3. Partial: constructed stage consumer exists; whole-run coverage and terminal predicates remain.
4. Partial: genI installs the stages, and this round identifies the call's installed list; visit attachment remains.
5. Done for public campaign replay by round 68; private event lists are not equated by that replay.
6. Open: same-instance inventory and visibility, factored saved_exactR3, installed-table score equality.
7. Open: joint terminal satisfier.
8. Open: both missing-label arms at nodeC, terminal window transport and mass bound.
9. Open: RR_end_R3.
10. Open: complete END size table.

Round 68's nodeC terminal and public replay and round 69's stage equality are reused. The old-verifier missing-label event is not a nodeC terminal transport. No endpoint or numerical table is claimed.

## Validation and handoff

Focused X20 compiles, source hashes, resource measurements, ordered search path and axiom audits are in RR-SALT-ROUND70-RECEIPTS.json; the path list is RR-SALT-ROUND16-LEAN-PATH.txt. Existing dependency objects were reused. Landing check exits 0.

Stopped at installedCall, before campaign visit attachment. Next prove that each visit's call is the evaluated installed call, then attach the valid-stage consumer and parameterise the missing-label terminal event. Status: target not yet established.
