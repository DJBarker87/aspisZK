# RR-SALT round 105: saved salt at a pre-sampled coordinate

Proved: on an actual installed nodeC visit, a saved leaf's salt is the installed pre-sampled value at its bounded call, attempt-family and leaf coordinate. This is a model result. The tree component of the logical coordinate, FreshSaltInventory, stored-byte routing, the joint satisfier, terminal mass bounds, installed-table score equality, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statement

`AspisRRSalt105Presampled.lean:16`, model theorem:

```lean
theorem saved_presampled_coordinate {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (seeds : Fin (8 * n) → NZ)
    (distinct : Function.Injective seeds)
    (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State)
    (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D (tapeOf seeds) C dec
      (complete (Round102.install (derivAddress D seeds) values emptyTable) H))
    (t : Tree) (l : Leaf) (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Fin n) (j : Fin 24) (i : Fin 262144),
      l.instanceId = ⟨8 * m.val + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧ m.val = v.history.replies.length ∧
      l.salt = values (Fintype.equivFin (DerivIndex n) (m,(j,i)))
```

The visit and save hypotheses select observed data. Distinct seeds are required for the installed-address lookup; they are not derived from sampled seeds. The sampled-seed collision must be charged by round 2's birthday term in the END bound. No restriction on adversarial submissions or queries is added. This theorem does not identify the tree with the family of that coordinate, prove the full inventory, or establish a probability bound.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94.
4. Partial: installed events, replay and visit consumer; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: the saved salt equals its installed pre-sampled coordinate value, and its instance and position match that coordinate; the tree match and full inventory remain. Distinct seeds require the birthday charge; installed-table score equality and label producer attachment remain open.
7. Open: joint terminal satisfier.
8. Partial: terminal hidden-label inclusion and stored-label observation; stored-byte routing and terminal mass bounds remain.
9. Open: RR_end_R3.
10. Open: END size table.

## Validation and handoff

The focused X20 compile and axiom audit are in RR-SALT-ROUND105-RECEIPTS.json. Earlier dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

The generic stored-routing claim already fails for an unrestricted submission with no suffix queries, as shown by `Round164.stored_routing_not_universal`; that diagnostic does not establish a missing-label witness. The next step is an execution-specific stored-arm transport or a counterexample for the full event, without restricting submissions or queries. Complete the tree-coordinate match and instantiate FreshSaltInventory, then establish the joint satisfier on one real-shaped run. Status: target not yet established.
