# RR-SALT round 125: terminal witness coordinate

Proved that a terminal semantic witness selects an actual visit and a saved leaf, and attached that same leaf to its bounded pre-sampled coordinate and completed stage. Proved the visit-list equality for the installed experiment. The salt's absence from the adversary's submission view, adaptive salt-guess and window masses, birthday charge, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: these model theorems advance RR obligation 15 toward obligation 13; neither is closed. They are not source refinements or probability bounds.

`AspisRR.RoundSalt125.terminal_saved_visit` (AspisRRSalt125Witness.lean:17):

```lean
theorem terminal_saved_visit (dec : LiteralByteProtocol.Decoder)
    (z : Round56.Observation)
    (arm : Round56.Semantic dec z (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec z p kind v id t)) :
    ∃ (id : CommitmentId) (v : Invocation SRun) (t : Tree) (event : Nat) (l : Leaf),
      v ∈ z.2.2.2 ∧ Round56.LeafRead z v event t l ∧
      Round49.Saved v.call.privateRun t l ∧ l.instanceId = id ∧
      l.label ∉ Round132.shownFor z.2.2.2 id
```

`AspisRR.RoundSalt125.terminal_saved_coordinate` (AspisRRSalt125Coordinate.lean:18):

```lean
theorem terminal_saved_coordinate {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (z : Round56.Observation)
    (visits : z.2.2.2 = RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
    (arm : Round56.Semantic dec z (fun p _ kind v id t =>
      RoundSalt94.preimageAt nodeC dec z p kind v id t)) :
    ∃ (id : CommitmentId) (v : Invocation SRun) (t : Tree) (event : Nat) (l : Leaf)
      (m : Fin n) (j : Fin 24) (i : Fin 262144) (y : Yc) (mid root : State),
      Round56.LeafRead z v event t l ∧ l.instanceId = id ∧
      l.label ∉ Round132.shownFor z.2.2.2 id ∧
      completed nodeC (famT (stageFamily y)) (stageId v.history.replies.length y)
        (stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
          (stageId v.history.replies.length y) root
          (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
        (complete (Round102.install (derivAddress D seeds) values emptyTable) H) 18 ∈
          RoundSalt82.visitStages D (tapeOf seeds)
            (complete (Round102.install (derivAddress D seeds) values emptyTable) H) v ∧
      l = stageLeaf D (tapeOf seeds) v.history v.history.replies.length y mid
        (stageId v.history.replies.length y) root
        (complete (Round102.install (derivAddress D seeds) values emptyTable) H) i.val ∧
      j.val = y.s ∧ m.val = v.history.replies.length ∧ t = famT (j.val % 3) ∧
      l.salt = values (Fintype.equivFin (DerivIndex n) (m,(j,i)))
```

`AspisRR.RoundSalt125.installed_visits` (AspisRRSalt125Coordinate.lean:50):

```lean
theorem installed_visits {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State) :
    (run (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
      (genI nodeC D (tapeOf seeds) C dec)).2.2.2 =
    RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
```

The `arm` hypothesis is the existing terminal semantic event, not a restriction on submitted or queried data. The `visits` hypothesis is an equality of the observation's visit list to the installed run's visit list; `installed_visits` proves it for every installed campaign, including the one-call campaign. The `distinct` seed hypothesis is satisfied by the concrete one-call seeds from round 106; a sampled-seed collision must still be charged in a probability bound. All remaining parameters are arbitrary. The coordinate theorem retains the selected event, same-instance non-visibility, stage, family, call index, leaf index and installed value; it does not establish absence of the salt or label from the submission view.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for the current one-call premises, item 8 is partial, and items 9–10 remain open. No quantitative table is justified by these results. The round 107 kernel-memory failure was not rerun; round 108's one-step campaign equality is its replacement. A direct concrete-witness extraction in this round also reached the kernel memory limit; the generic observation lemma and separately compiled coordinate attachment replace it without raising limits.

Stopped after attaching the coordinate: next establish actual submission-view salt non-exposure or compile an exposure finding, then bound the queried and invariant branches on the same experiment. The focused X20 compile and axioms audits are in RR-SALT-ROUND125-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
