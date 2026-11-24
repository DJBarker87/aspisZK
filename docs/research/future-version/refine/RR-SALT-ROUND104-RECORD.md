# RR-SALT round 104: named logs and stored-label observation

Proved: named sampler and campaign logs preserve the existing saved-coordinate statements, and the stored arm supplies a same-instance hidden label with an answer in the full observation log. These are model results. Routing the stored bytes to an issued suffix input, the joint satisfier, the terminal mass bounds, installed-table score equality, RR_end_R3 and the size table remain open. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt104Names.lean:24`, model theorem:

```lean
theorem saved_sampler_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      l.instanceId = ⟨8 * m + j.val / 3, ⟨j.val % 3, Nat.mod_lt _ (by decide)⟩⟩ ∧
      l.position = i.val ∧ m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ samplerLog D tape K m
```

`AspisRRSalt104Names.lean:38`, model theorem:

```lean
theorem saved_campaign_coordinate {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      m = v.history.replies.length ∧ l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ campaignLog D tape C dec K
```

The definitions `samplerLog` and `campaignLog` name the sampler and full campaign logs; `RoundSalt82.visits` and `visitStages` name the visit and stage expressions. The hypotheses select an actual visit and saved leaf. These wrappers preserve the earlier statements and do not establish a producer-phase attachment or probability bound.

`AspisRRSalt104Stored.lean:13`, model theorem:

```lean
theorem stored_label_log (D : LiteralByteProtocol.Decoder) (z : Round56.Observation)
    (arm : Round56.MissingLabelSHA D z) :
    ∃ (id : CommitmentId) (label : State) (address : Bytes),
      label ∈ Round133.honestFor z id ∧ (address,label) ∈ z.1 ∧
      label ∉ Round132.shownFor z.2.2.2 id ∧
      Round56.SuppliedLabel z.2.1.1.forgery.stored label
```

The hypothesis selects the stored event on the observation. Its conclusion retains same-instance visibility and the literal stored-byte window, and identifies an answer in the full observation log. It does not show the stored bytes are queried, identify an honest-phase producer entry, or establish a mass bound. No restriction on adversarial submissions or queries is added.

## Ten-item status

1–3. Done at model whole-visit consumer level in round 94.
4. Partial: installed events, replay and visit consumer; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: the coordinate inventory and duplicate target hold for distinct seeds. The sampled-seed collision is to be charged by the round 2 birthday term; installed-table score equality and label producer attachment remain open.
7. Open: joint terminal satisfier.
8. Partial: terminal hidden-label inclusion and stored-label observation; stored-byte routing and terminal mass bounds remain.
9. Open: RR_end_R3.
10. Open: END size table.

## Validation and handoff

The focused X20 compiles and axiom audits are in RR-SALT-ROUND104-RECEIPTS.json. Earlier dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at stored-byte routing: the semantic stored window and the full-log label answer do not identify an issued suffix input or an honest-phase producer entry. Next establish the appropriate execution-specific transport, then the joint satisfier on one real-shaped run. No numerical bound or source refinement is claimed. Status: target not yet established.
