# RR-SALT round 108: one-call joint satisfier

Proved: the installed nodeC experiment with one honest call and one arbitrary submission has an actual visit with a nonempty stage list, cache agreement, and the whole-visit tree consumer, using the concrete eight distinct attempt seeds. This is a model theorem. The stored-byte routing, tree-coordinate match, FreshSaltInventory attachment, terminal mass bounds, installed-table score equality, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt108Joint.lean:16`, model theorem, expands only the outer campaign constructor:

```lean
theorem campaign_adv (Pr : Program Bytes State Input) :
    (RoundSalt107.campaign Pr).toAdv 0 =
      .prove_h 0 (fun _ => Round188.advOf Pr)
```

`AspisRRSalt108Bridge.lean:16`, model theorem, identifies the unevaluated installed experiment with the named game:

```lean
theorem installed_game (D : R3Data) (tape : RTape)
    (Pr : Program Bytes State Input) (dec : LiteralByteProtocol.Decoder) :
    RoundSalt74.genI nodeC D tape (RoundSalt107.campaign Pr) dec =
      VisitTrace.experiment dec (terminal nodeC) (RoundSalt107.game D tape Pr)
```

`AspisRRSalt108Visits.lean:15`, model theorem, exposes the visit-list definition for an arbitrary campaign:

```lean
theorem visits_eq {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) :
    RoundSalt82.visits D tape C dec K = (run K (RoundSalt74.genI nodeC D tape C dec)).2.2.2
```

`AspisRRSalt108Visit.lean:15`, model theorem, transfers the existing witness by equality congruence:

```lean
theorem visits_nonempty (D : R3Data) (tape : RTape) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    RoundSalt82.visits D tape (RoundSalt107.campaign Pr) dec K ≠ []
```

`AspisRRSalt108Satisfier.lean:16`, model theorem, assembles the jointly satisfied facts:

```lean
theorem joint (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    Function.Injective RoundSalt106.seeds ∧
    ∃ v ∈ RoundSalt82.visits D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec K,
      RoundSalt82.visitStages D (tapeOf (n := 1) RoundSalt106.seeds) K v ≠ [] ∧
      TableAgrees K v.history.table ∧
      RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun
```

These statements have no proposition hypotheses. `D`, decoder, oracle and submission program are arbitrary inputs, not restrictions on adversarial behavior. The fixed seed vector establishes satisfiability for this fixture, not injectivity of sampled seeds: the sampled-seed collision requires its birthday charge. The theorem establishes a nonempty stage list and the whole-visit consumer together; it does not establish every probability attachment or the real program's refinement.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94. 4. Partial: installed events, replay and visit consumer; downstream attachment remains. 5. Done at public replay level in round 74. 6. Partial: saved salt's installed coordinate is known; tree match and inventory remain. 7. Done for the requested one-call model satisfier, with a concrete seed vector and unrestricted submission. 8. Partial: terminal hidden-label inclusion and stored-label observation; stored-byte routing and terminal mass bounds remain. 9. Open: RR_end_R3. 10. Open: END size table.

## Validation and handoff

The five focused X20 compiles and axiom audits are in RR-SALT-ROUND108-RECEIPTS.json; earlier dependency objects and the round 16 path-list file were reused. Landing check exits 0.

Round 107's direct conversion exceeded the kernel memory limit. The replacement first proves the outer campaign equality and the unevaluated game equality, then composes the visit-list characteristic equality using congruence; no height-18 construction is reduced. Direct rewriting of the evaluated visit expression in this round again grew toward the memory cap and was stopped; the equality-composition proof compiled. No limit was raised.

Next: establish the remaining same-stage tree-coordinate match for item 6 and route the stored bytes before the terminal mass bounds and END assembly. Status: target not yet established.
