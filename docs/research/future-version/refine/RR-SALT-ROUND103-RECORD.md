# RR-SALT round 103: nodeC terminal label log attachment

Proved: a label in the semantic inventory occurs as an answer in the observation log, and a nodeC terminal hidden-label query supplies an actual verifier input containing that label while the label is absent from the same-instance shown set. These are model theorems. The stored-arm routing, attachment to the producer's pre-sampled honest-answer inventory, joint satisfier, quantitative terminal mass, installed-table score equality, RR_end_R3 and END size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt103LabelLog.lean:17`, model theorem:

```lean
theorem honest_label_in_log (z : Round56.Observation) (id : CommitmentId) (label : State)
    (member : label ∈ Round133.honestFor z id) :
    ∃ address, (address,label) ∈ z.1
```

The membership hypothesis selects a label in the existing semantic inventory. The conclusion concerns the full observation log, not a producer honest-phase log or independent sampling.

`AspisRRSalt103LabelLog.lean:29`, model theorem:

```lean
theorem terminal_hidden_label_log {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (id : CommitmentId)
    (event : Round133.HiddenLabelQuery
      (RoundSalt95.terminalReads dec (run K (genI nodeC D tape C dec)))
      (fun _ => Round133.honestFor (run K (genI nodeC D tape C dec)) id)
      (fun _ => Round132.shownFor (run K (genI nodeC D tape C dec)).2.2.2 id)) :
    ∃ (k : Nat) (input : Bytes) (label : State) (address : Bytes),
      (RoundSalt95.terminalReads dec (run K (genI nodeC D tape C dec)))[k]? =
        some (VisitTrace.Origin.verifier,input) ∧
      (address,label) ∈ (run K (genI nodeC D tape C dec)).1 ∧
      label ∉ Round132.shownFor (run K (genI nodeC D tape C dec)).2.2.2 id ∧
      Round56.SuppliedLabel input label
```

The event hypothesis selects an existing nodeC terminal hidden-label query; all campaign parameters are arbitrary. The theorem identifies a verifier-origin input, a matching answer somewhere in the full observation log, its same-instance visibility exclusion and the supplied-label window. It neither shows that the stored proof bytes were queried nor that the answer belongs to the pre-sampled producer inventory. It introduces no restriction on submissions or adversarial queries and no cryptographic contract.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94.
4. Partial: installed events, replay and visit consumer; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: round 102 establishes the inventory and duplicate target for distinct seeds; seed collisions must be charged by the round 2 birthday term. The installed-table score equality and label producer attachment remain open.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion and the log attachment above; stored-arm routing and terminal mass bounds remain open.
9. Open: RR_end_R3.
10. Open: END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND103-RECEIPTS.json. Earlier dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at stored-arm routing and the producer-inventory attachment: semantic membership gives a full-log answer, which does not identify the producer honest phase. The next deliverable is an execution-specific attachment or a compiled counterexample to the proposed routing, followed by the joint satisfier. No numerical bound or source refinement is claimed. Status: target not yet established.
