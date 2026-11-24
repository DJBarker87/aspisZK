# RR-SALT round 96: pre-sampling the installed nodeC END trace

Proved: the installed nodeC END trace has exact derivation-address pre-sampling for every observation event, with the installed values recovered by the same completed oracle. Its missing-label split applies on each such completion. Open: inventory and visibility attachments, stored-arm routing, joint satisfier, terminal mass bounds, END endpoint and size table. These are model theorems, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt96Presampling.lean:19`, model theorem:

```lean
theorem installed_event_presampling {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    Round154.mass (RoundSalt74.genI nodeC D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (RoundSalt74.genI nodeC D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0)) ∧
    ∀ (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State) i,
      complete (Round102.install (derivAddress D t) values emptyTable) H
        (derivAddress D t i) = values i
```

The injectivity hypothesis is the existing distinct-seeds case; it imposes no restriction on adversary submissions or queries. The equality retains the actual installed campaign, chronological lazy oracle and complete observation. It does not establish the saved-leaf inventory or a label-window bound.

`AspisRRSalt96Presampling.lean:39`, model theorem:

```lean
theorem presampled_missing_split {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (missing : RoundSalt94.missingLabel nodeC dec
      (run (complete (Round102.install (derivAddress D t) values emptyTable) H)
        (RoundSalt74.genI nodeC D (tapeOf t) C dec))) :
    let z := run (complete (Round102.install (derivAddress D t) values emptyTable) H)
      (RoundSalt74.genI nodeC D (tapeOf t) C dec)
    Round56.MissingLabelSHA dec z ∨
      ∃ id, Round133.HiddenLabelQuery (RoundSalt95.terminalReads dec z)
        (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id)
```

The missing hypothesis selects the existing event. The stored arm is retained as an alternative; the terminal arm identifies a hidden-label query on the same completed oracle. This is not a stored-byte routing theorem or a quantitative estimate. No new cryptographic assumptions or external contracts are introduced.

## Ten-item status

1. Done at the model whole-visit consumer level in round 94.
2. Done at the model whole-visit marker level in round 94.
3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed nodeC events, replay, visit consumer and terminal missing-event split are established; full downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: exact pre-sampling now covers the installed nodeC END trace; same-instance saved-label inventory, visibility, factored saved_exactR3 and installed-table score remain open.
7. Open: joint terminal satisfier.
8. Partial: nodeC acceptance paths and terminal hidden-label inclusion are established; stored-arm routing and both mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compile and axiom audit are in RR-SALT-ROUND96-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after the installed END pre-sampling law and pointwise split on the same completed oracle. Next derive the saved-label inventory and visibility from actual installed visits, route the stored arm, and build the joint real-shaped satisfier. Status: target not yet established.
