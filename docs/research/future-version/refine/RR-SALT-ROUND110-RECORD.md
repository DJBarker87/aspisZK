# RR-SALT round 110: one-call inventory and terminal observation

Proved: the one-call joint satisfier has FreshSaltInventory and the duplicate-event bound on the same installed nodeC experiment; a terminal-arm witness on that experiment yields an actual verifier query and its matching historical log answer. These are model theorems. Stored-byte routing, terminal mass bounds, installed-table score equality, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt110Joint.lean:19`, model theorem:

```lean
theorem joint_inventory (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input) :
    Function.Injective RoundSalt106.seeds ∧
    Round160.FreshSaltInventory
      (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds) (RoundSalt107.campaign Pr) dec)
      (Fintype.card (RoundSalt17.DerivIndex 1))
      (RoundSalt17.derivAddress D RoundSalt106.seeds) RoundSalt102.derivCoord ∧
    Round154.DuplicateTarget
      (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds) (RoundSalt107.campaign Pr) dec)
      (Round160.duplicateEps (Fintype.card (RoundSalt17.DerivIndex 1))) ∧
    ∃ v ∈ RoundSalt82.visits D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec K,
      RoundSalt82.visitStages D (tapeOf (n := 1) RoundSalt106.seeds) K v ≠ [] ∧
      TableAgrees K v.history.table ∧
      RoundSalt55.WellFormedTree nodeC v.publicInput v.history v.call.privateRun
```

`AspisRRSalt110Terminal.lean:18`, model theorem:

```lean
theorem one_call_terminal_log (D : R3Data) (dec : LiteralByteProtocol.Decoder)
    (K : Bytes → State) (Pr : Program Bytes State Input)
    (arm : Round56.Semantic dec
      (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
        (RoundSalt107.campaign Pr) dec)) (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec
        (run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
          (RoundSalt107.campaign Pr) dec)) p kind v id t)) :
    let z := run K (genI nodeC D (tapeOf (n := 1) RoundSalt106.seeds)
      (RoundSalt107.campaign Pr) dec)
    ∃ (id : CommitmentId) (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec z)[k]? = some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ z.1 ∧ label ∉ Round132.shownFor z.2.2.2 id ∧
      Round56.SuppliedLabel input label
```

`joint_inventory` takes arbitrary data, decoder, oracle and submission program; it adds no proposition restricting submissions or queries. It joins the existing concrete seed injectivity, visit, stage, cache and consumer witness with the existing structural inventory and duplicate bound. The fixed seeds show compatibility; the sampled-seed collision still needs its birthday charge. The duplicate bound is on the oracle law for these fixed distinct seeds and does not bound the terminal event.

`one_call_terminal_log` takes arbitrary data, decoder, oracle and submission program. Its `arm` hypothesis selects a terminal semantic-preimage event; it does not restrict the adversary. The conclusion records a verifier-origin input containing the historical label, an observation-log answer and same-instance nonvisibility. It does not prove a mass bound, independence, or that the terminal event occurs.

## Stored routing and remaining work

Round 165's `AspisRR.Round165.Routing.accepted_no_whole_stored` is an already compiled counterexample to whole-stored-proof issuance even on an accepted old-address verifier run. It does not decide whether every individual hidden label window is issued, or establish a nodeC counterexample. Round 165 instead rebuilds the residual and END theorem with the terminal arm alone; its nodeC counterpart and quantitative adaptive label transport are still owed. No routing premise is imposed here. Pre-sampling the derivation addresses supplies an exact law for fixed injective addresses, but does not establish blindness of adaptive salted leaf labels or publication; it does not by itself discharge the terminal mass target.

The round 107 direct visit conversion exceeded the kernel memory limit; round 108 replaced it with one-step characteristic equalities and congruence without reducing the height-18 construction. Two attempts to restate the existing routing counterexample were stopped before completion; no result from those attempts is used.

## Ten-item status

1–3. Done at model whole-visit consumer level. 4. Partial: installed events, replay and visit consumer; downstream attachment remains. 5. Done at public replay level. 6. Partial: same-stage coordinate and inventory joined; sampled seed collision accounting and downstream assembly remain. 7. Done for the visit-level one-call model satisfier; inventory and duplicate bound now hold on it as well. 8. Partial: terminal event yields the actual verifier window and historical log answer; stored routing and terminal mass remain open. 9. Open: RR_end_R3. 10. Open: END size table.

## Validation and handoff

The two focused X20 compiles and axiom audits are recorded in RR-SALT-ROUND110-RECEIPTS.json; existing dependency objects and the round 16 path-list file were reused. Landing check exits 0.

Next: establish the nodeC terminal-only residual and adaptive label visibility transport on the END experiment, accounting for the distinct-seed birthday term, then assemble RR_end_R3 and its size table. Status: target not yet established.
