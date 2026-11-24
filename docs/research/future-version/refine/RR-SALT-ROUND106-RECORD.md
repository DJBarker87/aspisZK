# RR-SALT round 106: seed and visit ingredients

Proved: eight explicit nonzero attempt seeds are distinct; every nodeC visit has a stage, cache agreement and the whole-visit tree consumer; an operational game with one honest call and a submission has a visit, and a terminal experiment preserves visit existence. These are model results. The requested joint satisfier remains open: the game-level existence has not been connected to the named instrumented nodeC experiment in one compiled statement. Stored-byte routing, the tree-coordinate match, FreshSaltInventory, terminal mass bounds, installed-table score equality, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt106Seeds.lean:10` defines `seeds : Fin 8 → NZ` as constant-byte states with byte values 1 through 8. `AspisRRSalt106Seeds.lean:18`, model theorem, has no hypotheses:

```lean
theorem seeds_injective : Function.Injective seeds
```

This establishes distinctness for this fixture only. It does not establish that randomly sampled seeds are distinct; their collision must be charged by the existing birthday term.

`AspisRRSalt106Visit.lean:17`, model theorem:

```lean
theorem stages_nonempty (D : R3Data) (tape : RTape) (K : Bytes → State)
    (v : Invocation SRun) : RoundSalt82.visitStages D tape K v ≠ []
```

Its inputs are arbitrary; the result follows because every call has at least one attempt. It does not assert that `v` is an actual visit.

`AspisRRSalt106Visit.lean:29`, model theorem:

```lean
theorem visit_stage_cache {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    RoundSalt82.visitStages D tape K v ≠ [] ∧
    TableAgrees K v.history.table ∧
    RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun
```

The sole proposition hypothesis selects an actual visit; it does not constrain submissions or queries. This assembles existing cache and tree results and does not itself prove that a visit exists.

`AspisRRSalt106Witness.lean:16`, model theorem:

```lean
theorem experiment_has_visit (dec : LiteralByteProtocol.Decoder) (d : Decision)
    (K : Bytes → State) (P : Trace SRun Outcome)
    (h : (run K P).2.2.2 ≠ []) :
    (run K (VisitTrace.experiment dec d P)).2.2.2 ≠ []
```

The hypothesis is an observed visit in the underlying trace; the terminal experiment preserves its existence. No submission or query is restricted.

`AspisRRSalt106Witness.lean:30`, model theorem:

```lean
theorem game_has_visit (sample : Nat → Fin 1 → Program Bytes State Public)
    (code : Fin 1 → Public → History → Program Bytes State (JointCall SRun))
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    (run K (VisitTrace.game sample code Round155.tape Round155.tape
      (.prove_h 0 (fun _ => Round188.advOf Pr)) 0 [] [] 0 Round168.Fixed.initial)).2.2.2 ≠ []
```

The inputs are arbitrary, including the submission program. This proves existence at the operational game level, not yet the requested joint theorem for the installed nodeC experiment.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94. 4. Partial: installed events, replay and visit consumer; downstream attachment remains. 5. Done at public replay level in round 74. 6. Partial: the saved salt's installed coordinate is known; tree match and inventory remain. Distinct sampled seeds require the birthday charge. 7. Partial: explicit distinct seeds, selected-visit facts, and separate game and experiment visit-existence lemmas; their concrete joint instance remains open. 8. Partial: terminal hidden-label inclusion and stored-label observation; stored-byte routing and terminal mass bounds remain. 9. Open: RR_end_R3. 10. Open: END size table.

## Validation and handoff

Focused X20 compile and axiom audits are in RR-SALT-ROUND106-RECEIPTS.json; the path-list file from round 16 and earlier dependency objects were reused. Landing check exits 0.

The attempted direct connection of the game witness to the named instrumented experiment exceeded the elaboration depth or kernel memory limit. The next step is to name the relevant game and terminal visit expressions and prove their characteristic equalities without unfolding the height-18 campaign, then instantiate the explicit seeds and combine the visit, stage, cache, and consumer facts. Stored-byte routing remains open. Status: target not yet established.
