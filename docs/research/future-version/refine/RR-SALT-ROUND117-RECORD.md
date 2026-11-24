# RR-SALT round 117: fixed stored-window counting

Proved a fixed-string uniform-label window bound. The adaptive one-call unrouted-event mass, hidden-label-query mass, terminal bound, RR_end_R3 and size table remain open. Out of scope: the real program; any bit figure.

Obligation note: this model counting lemma advances RR obligation 15 toward obligation 13; neither is closed.

`AspisRR.RoundSalt117.fixed_stored_windows` (AspisRRSalt117Window.lean:17) has the full statement:

```lean
(B : Nat) (stored : Bytes) :
  mean (fun labels : Fin B → State =>
    if ∃ i, Round56.SuppliedLabel stored (labels i) then (1:ℚ) else 0) ≤
    ((stored.length - 31 : Nat) : ℚ) * B / (2:ℚ)^256
```

There are no hypotheses: `stored` is a fixed byte string and the mean ranges uniformly over independent label coordinates. The proof specializes round 133's fixed-window kernel to a singleton verifier-origin input, retaining all overlapping windows. This is a model counting lemma, not a source refinement or a mass bound for the one-call game. In that game the stored bytes are chosen after observations and can depend on oracle answers; applying this fixed-string bound requires a proved adaptive, label-blind transport and ownership/visibility attachment. No restriction on submissions or queries is introduced. The exact pre-sampling salt law of round 160 does not by itself provide that transport for hidden labels.

Items 1–3 remain done at model whole-visit level; item 4 is partial, item 5 is done at public replay level, item 6 is partial, item 7 is done for its current one-call premises, item 8 is partial, and items 9–10 are open. No new game premise was introduced. The distinct-seed condition still requires its birthday charge in the endpoint.

Stopped before an adaptive bound for `RoundSalt115.Unrouted` on the one-call game. Next construct the adaptive stopped-history transport for the actual stored output and show its hidden-label ownership and visibility attachments, without constraining the adversary; then bound terminal hidden-label queries, account for seed collisions, and assemble the endpoint and size table. The round 107 memory failure was not rerun.

Validation: the focused clean X20 compile and axioms audit are recorded in RR-SALT-ROUND117-RECEIPTS.json; earlier objects were reused. Landing check exits 0.

Status: target not yet established.
