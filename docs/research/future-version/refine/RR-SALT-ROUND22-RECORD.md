# RR-SALT round 22: derivation pre-sampling

Proved exact pre-sampling with installed-coordinate lookup and the simultaneous attempt-sensitive call census. The requested genR3 hidden-label inventory, adaptive stopped-cache transport, terminal numerical bound, RR_end_R3 and size table remain open. These model lemmas advance RR obligation 15; they do not establish source refinement or the endpoint.

`AspisRR.RoundSalt22.presampled_coordinates` (lean/refine/AspisRRSalt22Presampling.lean:20) has the full statement:

```lean
theorem presampled_coordinates {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    Round154.mass (genR3 D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0)) ∧
    ∀ (values : Fin (Fintype.card (DerivIndex n)) → State) (H : Bytes → State) i,
      complete (Round102.install (derivAddress D t) values emptyTable) H
        (derivAddress D t i) = values i := by
```

The installed table answers every reserved coordinate with the selected value, while preserving the exact END observation event law. It does not identify the coordinates of saved leaves or hidden labels.

`AspisRR.RoundSalt22.presampling_with_census` (lean/refine/AspisRRSalt22Presampling.lean:39) has the full statement:

```lean
theorem presampling_with_census {n : Nat} (D : R3Data) (C : CampN n)
    (dec : LiteralByteProtocol.Decoder) (t : Fin (8 * n) → NZ)
    (ht : Function.Injective t) (E : Round56.Observation → Prop) :
    (Round154.mass (genR3 D (tapeOf t) C dec) E =
      mean (fun values : Fin (Fintype.card (DerivIndex n)) → State =>
        lazyMean (Round104.materialize (genR3 D (tapeOf t) C dec))
          (Round102.install (derivAddress D t) values emptyTable)
          (fun r => if E r.2 then (1 : ℚ) else 0))) ∧
    ∀ (x : Public) (h : History) (K : Bytes → State),
      (eval K (callCodeR3 D (tapeOf t) 0 x h)).1.length ≤
        (3 * nAttempts D (tapeOf t) h) * 524287 + nAttempts D (tapeOf t) h := by
```

The two established facts apply to the same parameters. The census bounds one call's reads, not a campaign-wide origin census. For both theorems the sole proposition hypothesis is `Function.Injective t`, needed to identify distinct derivation addresses; seed collisions require a separate charge. All other arguments are universally quantified. There is no restriction on adversarial submissions or queries.

The remaining work starts with the actual save and hidden-label attachment for genR3, including the relationship of those labels to the derivation addresses and tree outputs. The stopped-cache coverage certificate must then be constructed for the adaptive experiment; pre-sampling alone does not supply that coupling. The numerical terminal bound and stored arm, END composition, and requested table are consequently not established. No counterexample is claimed from the absence of a proof.

The clean compile receipt is in `RR-SALT-ROUND22-RECEIPTS.json`, with the committed path list `RR-SALT-ROUND1-LEAN-PATH.txt`. The source revision, module hash, attempt, exit, time, memory, swap, cap, axioms and ordered X20 search path are recorded there. Existing dependency objects were reused. Landing check exits 0.

Out of scope: the real program; any bit figure.
Status: target not yet established.
