# RR-SALT round 101: saved salts in the pre-sampled inventory

Proved: at every actual installed nodeC visit, a saved salt has one bounded derivation coordinate with a populated sampler table entry and a matching entry in the full campaign log. Every campaign save has a derivation address in the finite pre-sampling inventory, and its label and salt agree with the executing oracle. Under distinct attempt seeds, its salt equals the corresponding installed pre-sampled value. These are model theorems, not source refinements. The coordinate equality required by FreshSaltInventory, the installed-table score equality, stored-arm routing, joint satisfier, terminal mass bounds, RR_end_R3 and the END size table stay open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt101Visible.lean:19`, model theorem:

```lean
theorem saved_salt_visible {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (run K (genI nodeC D tape C dec)).1
```

The visit and save hypotheses select actual observations. The call index is bounded; the same address gives the saved salt, has a populated table entry and occurs in the campaign log. No seed-distinctness hypothesis is used.

`AspisRRSalt101Inventory.lean:18`, model theorem:

```lean
theorem campaign_saved_inventory {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (C : CampN n) (dec : LiteralByteProtocol.Decoder) (K : Bytes → State)
    (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave (run K (genI nodeC D (tapeOf seeds) C dec)).2.2.2 t l) :
    ∃ i : Fin (Fintype.card (DerivIndex n)),
      l.label = K l.address ∧ l.salt = K (derivAddress D seeds i) ∧
      (derivAddress D seeds i, l.salt) ∈ (run K (genI nodeC D (tapeOf seeds) C dec)).1
```

The save hypothesis selects an actual campaign save. The indexed address belongs to the exact inventory used for pre-sampling; the label and salt use the same executing oracle. This does not identify the logical leaf coordinate with that inventory index.

`AspisRRSalt101Presampled.lean:17`, model theorem:

```lean
theorem presampled_saved_inventory {n : Nat} (D : R3Data) (seeds : Fin (8*n) → NZ)
    (distinct : Function.Injective seeds) (C : CampN n) (dec : LiteralByteProtocol.Decoder)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (t : Tree) (l : Leaf)
    (saved : Round67.HonestSave
      (run (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
        (genI nodeC D (tapeOf seeds) C dec)).2.2.2 t l) :
    ∃ i, l.salt = values i ∧
      (derivAddress D seeds i, l.salt) ∈
        (run (complete (Round102.install (derivAddress D seeds) values emptyTable) H)
          (genI nodeC D (tapeOf seeds) C dec)).1
```

The save hypothesis selects an actual campaign save. Distinct seeds ensure the derivation addresses are injective; this is the existing pre-sampling condition, not a restriction on adversarial submissions or queries. The saved salt is the installed value at the same index whose address occurs in the full log.

There are no cryptographic assumptions or external contracts. The distinctness premise is used only in the pre-sampled theorem; the other theorems apply for arbitrary tapes or seeds and arbitrary campaigns, decoders and complete oracles.

## Ten-item status

1–3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed events, public replay and visit consumer established; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: same-witness presence and full-log visibility and campaign-wide membership in the pre-sampling inventory are established. The logical coordinate assignment for FreshSaltInventory, its injective-address instance and the installed-table score equality remain.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion established in round 95; stored-arm routing and mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND101-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped before the logical coordinate assignment required to instantiate FreshSaltInventory: the saved-salt witness must be tied to the same stage's tree, instance identifier and leaf position. Next establish that match, route the stored arm, and construct the joint satisfier. No terminal mass bound or numerical table is claimed. Status: target not yet established.
