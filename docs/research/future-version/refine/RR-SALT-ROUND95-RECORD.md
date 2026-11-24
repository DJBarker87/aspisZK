# RR-SALT round 95: nodeC terminal path and hidden-label inclusion

Proved: accepted nodeC terminal executions expose the authenticated opening paths and their recorded reads; the semantic terminal-preimage arm implies a same-instance hidden-label query on the actual terminal replay, and this implication is attached to the installed campaign. Open: the stored-arm routing, inventory and probability transport, factored saved_exactR3, joint terminal satisfier, END endpoint and size table. These are model theorems, not source refinement. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt95Paths.lean:19`: model theorem.

```lean
theorem accepted_paths (D : LiteralByteProtocol.Decoder)
    (P : Program Bytes State Outcome) (H : Bytes → State)
    (accepted : (eval H (AspisRR.experiment D (RoundSalt68.terminal nodeC) P)).2.2 = true) :
    ∃ (p : Parsed) (q : Fin 22 → Fin 262144),
      parseSummed (eval H P).2.forgery.stored = some p ∧
      ∀ kind, kind < 3 → ∀ pos, pos < 22 →
        ∃ path : Path (BinMultiproof.slots 18 (index q kind pos)),
          RoundKS23.fold path (H (leaf p kind pos)) H = committedRoot p kind ∧
          ∀ a ∈ (leaf p kind pos :: RoundKS23.trace path (H (leaf p kind pos)) H),
            (a,H a) ∈ (eval H (AspisRR.experiment D (RoundSalt68.terminal nodeC) P)).1
```

The acceptance hypothesis selects an accepted execution; it does not restrict submissions or queries. This establishes path reads in the model execution, not source refinement.

`AspisRRSalt95Terminal.lean:20`: model theorem.

```lean
theorem path_parent_window (H : Bytes → State) (log : List (Bytes × State))
    (label : State) {ss : List (Fin 2)} (path : Path ss)
    (nonempty : ss ≠ [])
    (recorded : ∀ a ∈ RoundKS23.trace path label H, (a,H a) ∈ log) :
    ∃ input value, (input,value) ∈ log ∧ Round56.SuppliedLabel input label
```

Nonempty and recorded select a nonempty model path and its recorded reads. This is a local model helper; it does not assert acceptance.

`AspisRRSalt95Terminal.lean:35`: model theorem.

```lean
theorem semantic_preimage_included (D : LiteralByteProtocol.Decoder)
    (z : Round56.Observation)
    (arm : Round56.Semantic D z (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC D z p kind v id t)) :
    ∃ id, Round133.HiddenLabelQuery (terminalReads D z)
      (fun _ => Round133.honestFor z id)
      (fun _ => Round132.shownFor z.2.2.2 id)
```

The arm hypothesis selects the existing semantic terminal event. Its same-instance visibility is retained; no inventory law or probability bound is asserted.

`AspisRRSalt95Campaign.lean:19`: model theorem.

```lean
theorem campaign_missing_split {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (H : Bytes → State)
    (missing : RoundSalt94.missingLabel nodeC dec
      (run H (RoundSalt74.genI nodeC D tape C dec))) :
    let z := run H (RoundSalt74.genI nodeC D tape C dec)
    Round56.MissingLabelSHA dec z ∨
      ∃ id, Round133.HiddenLabelQuery (terminalReads dec z)
        (fun _ => Round133.honestFor z id) (fun _ => Round132.shownFor z.2.2.2 id)
```

The missing hypothesis selects the existing event on the installed campaign. The stored branch remains unchanged; no routing or mass bound for it is asserted.

No new cryptographic assumptions or external contracts are introduced. Path and event hypotheses are structural or select observed executions; none limits adversary submissions or queries.

## Ten-item status

1. Done at the model whole-visit consumer level in round 94.
2. Done at the model whole-visit marker level in round 94.
3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed nodeC events, replay, visit consumer and terminal missing-event split are established; full downstream attachment remains.
5. Done at public replay level in round 74.
6. Open: same-instance inventory, visibility, factored saved_exactR3 and installed-table score.
7. Open: joint terminal satisfier.
8. Partial: nodeC acceptance paths and terminal semantic-arm hidden-label inclusion are established; stored-arm routing and both mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND95-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped after attaching the terminal semantic-arm inclusion to the installed nodeC campaign. Next attach its inventory and visibility to the pre-sampled END experiment, route the stored arm, and prove the quantitative bounds and joint satisfier. Status: target not yet established.
