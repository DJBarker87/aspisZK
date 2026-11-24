# RR-SALT round 100: sampler presence and visit visibility

Proved: an actual installed nodeC visit has a bounded call index and post-sampler history; a saved leaf's derivation address is populated in that history and appears in the sampler log. Separately, the sampler log of every actual visit is included in the full campaign log. The final composition of those witnesses, the full inventory, stored-arm routing, joint satisfier, terminal mass bounds, END endpoint and size table remain open. These are model theorems, not source refinements. Out of scope: the real program; any bit figure.

Obligation note: advances RR obligation 15, needed for obligation 13; neither is closed.

## Statements

`AspisRRSalt100Sampler.lean:17`, model theorem:

```lean
theorem sampler_derivation_present (D : R3Data) (tape : RTape) (m : Nat)
    (K : Bytes → State) (h : History) (j : Fin 24) (i : Fin 262144)
    (executed : j.val / 3 ≤ stopIdx D.P D.acc m (tape m) K) :
    let a := derivA D tape m (j,i)
    (a, K a) ∈ (eval K (sampleR D.P D.acc tape m 0)).1 ∧
    (stepHx (eval K (sampleR D.P D.acc tape m 0)) h).table a = some (K a)
```

The executed-stage bound selects a sampler stage; it does not constrain adversarial submissions or queries. It yields a matching sampler-log entry and populated table entry, without establishing an actual visit.

`AspisRRSalt100Visit.lean:16`, model theorem:

```lean
theorem visit_sampler_history {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
      v.history = stepHx (eval K (sampleR D.P D.acc tape m 0)) h
```

The visit hypothesis selects an actual installed campaign visit; it does not constrain submissions or queries. The call index is bounded and the visit history is the post-sampler history.

`AspisRRSalt100Saved.lean:20`, model theorem:

```lean
theorem saved_salt_present {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) (t : Tree) (l : Leaf)
    (saved : Round49.Saved v.call.privateRun t l) :
    ∃ (m : Nat) (j : Fin 24) (i : Fin 262144), m < n ∧
      m = v.history.replies.length ∧
      l.salt = K (derivA D tape m (j,i)) ∧
      v.history.table (derivA D tape m (j,i)) = some l.salt ∧
      (derivA D tape m (j,i), l.salt) ∈ (eval K (sampleR D.P D.acc tape m 0)).1
```

The visit and save hypotheses select actual observations. The saved salt equals the oracle value at a populated per-call derivation entry, with that entry in the sampler log. It does not itself state membership in the full campaign log.

`AspisRRSalt100Visible.lean:16`, model theorem:

```lean
theorem visit_sampler_visible {n : Nat} (D : R3Data) (tape : RTape) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (K : Bytes → State) (v : Invocation SRun)
    (hv : v ∈ RoundSalt82.visits D tape C dec K) :
    ∃ (m : Nat) (h : History), m < n ∧ h.replies.length = m ∧
      v.history = stepHx (eval K (sampleR D.P D.acc tape m 0)) h ∧
      ∀ e ∈ (eval K (sampleR D.P D.acc tape m 0)).1,
        e ∈ (run K (RoundSalt74.genI nodeC D tape C dec)).1
```

The visit hypothesis selects an actual visit. Every entry of its sampler log is in the full installed campaign log; this theorem does not select a saved salt.

There are no cryptographic assumptions or external contracts. The executed-stage condition in the sampler helper is derived for actual saved stages in `saved_salt_present`.

## Ten-item status

1–3. Done at the model whole-visit consumer level in round 94.
4. Partial: installed events, public replay and visit consumer established; downstream attachment remains.
5. Done at public replay level in round 74.
6. Partial: sampler presence, a bounded call index, and visit-level sampler visibility are established separately; their final same-witness composition, full inventory and installed-table score remain.
7. Open: joint terminal satisfier.
8. Partial: nodeC terminal hidden-label inclusion established; stored-arm routing and mass bounds remain.
9. Open: RR_end_R3.
10. Open: complete END size table.

## Validation and handoff

Focused X20 compiles and axiom audits are in RR-SALT-ROUND100-RECEIPTS.json. Existing dependency objects and RR-SALT-ROUND16-LEAN-PATH.txt were reused. Landing check exits 0.

Stopped at the final same-witness composition of `saved_salt_present` and `visit_sampler_visible`: the attempted composition reached elaboration depth while applying the log inclusion. Next prove that composition, identify the indexed full inventory, route the stored arm and construct the joint satisfier. No terminal mass bound or numerical table is claimed. Status: target not yet established.
